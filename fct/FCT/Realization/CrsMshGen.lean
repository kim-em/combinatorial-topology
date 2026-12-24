module

public import FCT.Realization.CrsMsh
public import FCT.Realization.BundleIsoPart
public import FCT.Realization.GeneralBundle
public import FCT.Realization.ConservativityOpenTower
public import FCT.Geometry.CompletionCoarsening

/-!
# Mesh coarsenings realizing coarsenings of general truss towers

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Obs 4.124 and Constr 4.125: a
coarsening `c : T → S` of general `n`-trusses is realized by a **mesh coarsening**
`CrsMsh c : CMsh T → CMsh S`, a map of mesh towers whose maps of total spaces are homeomorphisms,
carrying the stratum of `e` into the stratum of `c e`, so that its entrance path truss map is `c`.

## Construction

DD compactify the coarsening (Obs 4.124), realize the compactified coarsening of closed trusses
(Constr 4.123) and restrict to the old cells.  Here the classifying mesh of a general tower is
built stage by stage over partial cellular models (`FCT.Realization.General`), so the same is done
one stage at a time.

* Over a homeomorphism `f` of the bases carrying the cell of `a` into the cell of `β a`
  (`PCellModel.CrsCompat`), a coarsening `c̄ : q → q'` over `β` of closed 1-truss bundles is
  realized over the partial bases.  The **coarsened family** `crsFamP` keeps, of the closed
  realization of `q`, the cuts of the elements retained by `c̄`, over the base stratification
  pulled back from the target.  It is closed, with singular limits, and has landing data against
  the closed realization `fullStage q'` of `q'`, whose cuts are global sheet heights.  The bundle
  isomorphism over a partial regular cell base (`MeshFamily.kappaPHomeo`) gives a homeomorphism
  `crsHomeoP` of the closed realizations carrying the cell of `e` into the cell of `c̄ e`
  (`leastVertex_crsHomeoP`).  This needs the old base cells of the target to be downward closed.
* When `c̄` keeps old and new elements apart, this homeomorphism restricts to the realizations
  restricted to the old elements (`crsHomeoOld`), which are the stages of the classifying meshes.
* Obs 4.124, one stage: an **endpoint-preserving** coarsening `c` (fibrewise regular, surjective,
  and keeping singular endpoints singular, `OneTrussStr.Hom.IsEPC`) completes, after pulling back
  along a map `β` of completed bases compatible with the retractions, to a coarsening
  `c.crsStageMap` of completed stages (from `FCT.Geometry.CompletionCoarsening`), which carries old
  elements along `c` and new elements to new elements.

## The hypotheses

* **Endpoint preservation** (`Tower.Hom.IsEndPres`).  DD's coarsenings (Term 2.214,
  Term 2.217) preserve endpoint types; the repository's 1-truss coarsenings need not.  Without it
  the completion has no coarsening: the closed point coarsens to the open point, whose completion
  has new ends that nothing old may go to.
* **Monotone regular ends of the target** below the top (`Tower.RegEndsMono`).  It keeps the old
  cells of every completed stage of the target downward closed, which the bundle isomorphism over
  a partial base uses.  Open towers, and towers of height at most two over the point, have it.

## Main declarations

* `PCellModel.CrsCompat`; `MeshFamily.fullStage`, `MeshFamily.crsFamP`,
  `isClosedLim_crsFamP`, `landData_crsFamP`, `height_crsFamP`.
* **`MeshFamily.crsHomeoP`**, `leastVertex_crsHomeoP`; **`MeshFamily.crsHomeoOld`**,
  `crsStageP`, `crsStagePHom`, `crsStageP_compat`.
* **`Bundle.HomOver.crsStageMap`**, `crsStageMap_stageIncl`, `stageRetr_crsStageMap`,
  `mem_range_of_crsStageMap`; `Tower.Hom.IsEndPres`.
* `stageCrs`, `stageCrsHom`, `stageCrs_compat`; **`CrsMshGenAux`**,
  **`isCoarsening_CrsMshGenAux`**, **`isNatSq_etrsCrsMshGenAux`**.
* **`CrsMshGen`**, **`isCoarsening_CrsMshGen`**, **`isNatSq_etrsCrsMshGen`**: over the point.
  Check: `Tests.collapseLeftTower` (`r s r s r → r s r`, open).

The stage maps are homeomorphisms carrying strata into strata; they are not claimed to be
simplexwise linear.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Truss

namespace FCT.Mesh

open FCT.Truss.Bundle

universe u v w

/-- Partial cellular models **compatible** with a homeomorphism over a poset map: the cell of `a`
goes into the cell of `α a`. -/
structure PCellModel.CrsCompat {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
    {X' : Type u} [TopologicalSpace X'] {S' : Type v} {τ' : X' → S'}
    {P P' : Type w} [PartialOrder P] [PartialOrder P'] {A : Set P} {A' : Set P'}
    (M : PCellModel τ P A) (M' : PCellModel τ' P' A') (f : CrsMap τ τ') (α : P →o P') :
    Prop where
  leastVertex_apply : ∀ x, OrdReal.leastVertex (M'.φ (f.toHomeomorph x)) =
    α (OrdReal.leastVertex (M.φ x))
  lab_ι : ∀ a ∈ A, f.lab (M.ι a) = M'.ι (α a)

namespace MeshFamily

/-! ### The closed realization over a partial base -/

section Full

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {C D : Type w} [PartialOrder C] [PartialOrder D] (q : Bundle C D) (A : Set C)

/-- Every element is old. -/
lemma isOldPart_univ : IsOldPart q A univ :=
  ⟨fun _ _ h ↦ (h trivial).elim, fun _ _ _ ↦ trivial⟩

@[simp] lemma loN_univ (z : C) : loN q univ z = 0 := by simp [loN]

@[simp] lemma hiN_univ (z : C) : hiN q univ z = 0 := by simp [hiN]

variable {A} [Fintype C] [DecidableEq C]

variable (hc : ∀ y, (q.fibre y).IsClosed) (M : PCellModel τ C A)

/-- **The closed realization of a closed 1-truss bundle over a partial cellular model of the
base**: all cuts are kept and both ends are closed. -/
abbrev fullStage : MeshFamily τ := genStage q M univ hc (isOldPart_univ q A)

variable {q hc M}

lemma fullStage_ncut_ι {z : C} (hz : z ∈ A) :
    (fullStage q hc M).ncut (M.ι z) = (q.fcard z + 1) / 2 := by
  rw [genStage_lift_ncut hz, loN_univ, hiN_univ]; rfl

lemma fullStage_ncut (x : X) :
    (fullStage q hc M).ncut (τ x) = (q.fcard (OrdReal.leastVertex (M.φ x)) + 1) / 2 := by
  rw [M.label]; exact fullStage_ncut_ι (M.leastVertex_mem x)

lemma fullStage_cut_ι {z : C} (hz : z ∈ A) (i : ℕ) (x : X) :
    (fullStage q hc M).cut (M.ι z) i x = q.sheetHeight q.fh (q.elt z (2 * i)) (M.φ x) := by
  rw [genStage_cut q M univ hc _ hz, loN_univ, Nat.add_zero]

lemma fullStage_cut (x : X) (i : ℕ) :
    (fullStage q hc M).cut (τ x) i x =
      q.sheetHeight q.fh (q.elt (OrdReal.leastVertex (M.φ x)) (2 * i)) (M.φ x) := by
  rw [M.label]; exact fullStage_cut_ι (M.leastVertex_mem x) i x

lemma fullStage_closed (x : X) :
    (fullStage q hc M).loClosed (τ x) ∧ (fullStage q hc M).hiClosed (τ x) := by
  refine ⟨?_, ?_⟩
  · change M.lift (fun c ↦ bot q c ∈ univ) False (τ x)
    rw [M.lift_label]; trivial
  · change M.lift (fun c ↦ top q c ∈ univ) False (τ x)
    rw [M.lift_label]; trivial

variable [Fintype D]

theorem isClosedLim_fullStage : (fullStage q hc M).IsClosedLim where
  continuous_lo := (isBundle_genStage (fun _ _ _ _ _ _ _ ↦ trivial)).continuous_lo
  continuous_hi := (isBundle_genStage (fun _ _ _ _ _ _ _ ↦ trivial)).continuous_hi
  closed := fullStage_closed
  lim := hasSingularLimits_genStage (fun _ _ _ _ _ _ _ ↦ trivial)

/-- **The cuts of the closed realization over a partial base are global**: sheet heights. -/
def globalCuts_fullStage : (fullStage q hc M).GlobalCuts M where
  g z j := q.sheetHeight q.fh (q.elt z (2 * j))
  continuous_g _ _ := continuous_sheetHeight _
  eq z hz j _ x hx := by
    replace hx : x ∈ closure (τ ⁻¹' {M.ι z}) := by rw [M.closure_preimage_label hz]; exact hx
    refine extendCut_eq_of_eqOn ((continuous_sheetHeight _).comp M.isEmbedding.continuous)
      (fun y (hy : τ y = M.ι z) ↦ ?_) hx
    rw [fullStage_cut_ι hz]; rfl

/-- The sheets of the closed realization over a partial base: the point realizing `e` has height
`fpos e + 1`, over the cell of the projection of `e`. -/
lemma fullStage_height (z : (fullStage q hc M).total) :
    (fullStage q hc M).height z.1.1 z.1.2 =
      q.fpos (OrdReal.leastVertex (genPt q M univ hc (isOldPart_univ q A) z)) + 1 := by
  have := congrArg Prod.snd (genStage_tot z).1
  change (fullStage q hc M).height z.1.1 z.1.2 = _ at this
  rw [this]; simp [genLabel]

lemma fullStage_leastVertex (z : (fullStage q hc M).total) :
    OrdReal.leastVertex (M.φ z.1.1) =
      q.proj (OrdReal.leastVertex (genPt q M univ hc (isOldPart_univ q A) z)) := by
  rw [φ_eq_map z, OrdReal.leastVertex_map]

end Full

/-! ### Old parts inside the closed realization -/

section OldPart

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {C D : Type w} [PartialOrder C] [PartialOrder D] [Fintype C] [DecidableEq C]
  {q : Bundle C D} {A : Set C} {M : PCellModel τ C A} {O : Set D}
  {hc : ∀ y, (q.fibre y).IsClosed} (hO : IsOldPart q A O)

local notation "lv" => OrdReal.leastVertex

lemma full_lo (x : X) : (fullStage q hc M).lo x = 0 := rfl

include hO in
/-- The realization restricted to old elements lies in the closed realization. -/
lemma total_subset_full : (genStage q M O hc hO).total ⊆ (fullStage q hc M).total := by
  rintro ⟨x, t⟩ h
  change t ∈ (genStage q M O hc hO).supp x at h
  change t ∈ (fullStage q hc M).supp x
  rw [mem_supp_genStage] at h ⊢
  exact ⟨h.1.imp id fun h ↦ ⟨trivial, h.2⟩, h.2.imp id fun h ↦ ⟨trivial, h.2⟩⟩

variable [Fintype D]

lemma genPt_eq_full (z : (genStage q M O hc hO).total) :
    genPt q M O hc hO z = genPt q M univ hc (isOldPart_univ q A) ⟨z.1, total_subset_full hO z.2⟩ :=
  rfl

/-- **A point of the closed realization is old iff its cell is old.** -/
theorem mem_old_iff (z : (fullStage q hc M).total) :
    z.1 ∈ (genStage q M O hc hO).total ↔ lv (genPt q M univ hc (isOldPart_univ q A) z) ∈ O := by
  constructor
  · intro h
    exact (genStage_tot (q := q) (M := M) (O := O) (hc := hc) (hO := hO) ⟨z.1, h⟩).2.1
  · intro he
    set e := lv (genPt q M univ hc (isOldPart_univ q A) z)
    obtain ⟨⟨x, t⟩, hz⟩ := z
    have hF := fullStage_height (q := q) (hc := hc) (M := M) ⟨(x, t), hz⟩
    have hb := fullStage_leastVertex (q := q) (hc := hc) (M := M) ⟨(x, t), hz⟩
    change (fullStage q hc M).height x t = q.fpos e + 1 at hF
    change lv (M.φ x) = q.proj e at hb
    have hzs : t ∈ (fullStage q hc M).supp x := hz
    change t ∈ (genStage q M O hc hO).supp x
    rw [mem_supp_genStage] at hzs ⊢
    obtain ⟨hl, hh⟩ := (fullStage_closed (q := q) (hc := hc) (M := M)) x
    have hodd := fmax_fcard_odd hc (q.proj e)
    have hn := fullStage_ncut (q := q) (hc := hc) (M := M) x
    rw [hb] at hn
    refine ⟨hzs.1.imp id fun ht ↦ ⟨?_, ht.2⟩, hzs.2.imp id fun ht ↦ ⟨?_, ht.2⟩⟩
    · obtain ⟨h0, hcut⟩ := (fullStage q hc M).lo_cut x hl
      have h1 : (fullStage q hc M).height x t = 2 * 0 + 1 :=
        (fullStage q hc M).height_eq_odd_iff.2 ⟨h0, by rw [hcut, full_lo]; exact ht.2⟩
      have he0 : e = bot q (q.proj e) :=
        eq_of_fpos_eq ((q.fibre _).fmin).2.symm (by rw [fpos_bot]; omega)
      rw [hb, ← he0]; exact he
    · obtain ⟨h0, hcut⟩ := (fullStage q hc M).hi_cut x hh
      have h1 : (fullStage q hc M).height x t =
          2 * ((fullStage q hc M).ncut (τ x) - 1) + 1 :=
        (fullStage q hc M).height_eq_odd_iff.2 ⟨by omega, by rw [hcut]; exact ht.2⟩
      have he0 : e = top q (q.proj e) :=
        eq_of_fpos_eq ((q.fibre _).fmax).2.symm (by rw [fpos_top]; omega)
      rw [hb, ← he0]; exact he

end OldPart

/-! ### The coarsened family over a partial base -/

section CrsP

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {X' : Type u} [TopologicalSpace X'] {S' : Type v} {τ' : X' → S'}
  {C D C' D' : Type w} [PartialOrder C] [PartialOrder D] [PartialOrder C'] [PartialOrder D']
  [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
  {q : Bundle C D} {q' : Bundle C' D'} {β : C →o C'} {c : q.HomOver q' β}
  (hcr : c.IsCoarsening) (hc : ∀ y, (q.fibre y).IsClosed) (hc' : ∀ y, (q'.fibre y).IsClosed)
  {A : Set C} {A' : Set C'} {M : PCellModel τ C A} {M' : PCellModel τ' C' A'}
  {f : CrsMap τ τ'} (hM : M.CrsCompat M' f β)

local notation "lv" => OrdReal.leastVertex

include hM in
omit [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] in
lemma lv_mem' (x : X) : β (lv (M.φ x)) ∈ A' := by
  rw [← hM.leastVertex_apply]; exact M'.leastVertex_mem _

include hM in
omit [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] in
lemma label_applyP (x : X) : τ' (f.toHomeomorph x) = M'.ι (β (lv (M.φ x))) := by
  rw [M'.label, hM.leastVertex_apply]

include hM in
omit [Fintype C] [DecidableEq C] in
lemma ncut_fullP (x : X) :
    (fullStage q' hc' M').ncut (τ' (f.toHomeomorph x)) = (q'.fcard (β (lv (M.φ x))) + 1) / 2 := by
  rw [fullStage_ncut, hM.leastVertex_apply]

variable (c M) in
/-- The `i`-th retained cut over a point of the partial base: the sheet height of the `i`-th
retained element over its cell. -/
def crsCutP (i : ℕ) (x : X) : ℝ := q.sheetHeight q.fh (c.ret (lv (M.φ x)) i) (M.φ x)

include hM in
omit [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] in
lemma preimage_crsP {z : C'} (hz : z ∈ A') :
    (fun x ↦ τ' (f.toHomeomorph x)) ⁻¹' {M'.ι z} =
      ⋃ b : {b : C // b ∈ A ∧ β b = z}, τ ⁻¹' {M.ι b.1} := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_iUnion, label_applyP hM]
  constructor
  · intro h
    exact ⟨⟨_, M.leastVertex_mem x, M'.injOn (lv_mem' hM x) hz h⟩, M.label x⟩
  · rintro ⟨⟨b, hbA, rfl⟩, h⟩
    rw [M.label] at h
    rw [M.injOn (M.leastVertex_mem x) hbA h]

omit [DecidableEq C] [Fintype C'] [DecidableEq C'] in
include hcr hc hc' hM in
/-- **Retained cuts have singular limits**: along the coarsened stratum of `z`, the `i`-th
retained cut tends at any point `x₀` to the retained cut of the landing index. -/
theorem tendsto_crsCutP {z : C'} (hz : z ∈ A') {i : ℕ} (hi : i < (q'.fcard z + 1) / 2) (x₀ : X) :
    Tendsto (crsCutP c M i) (𝓝[(fun x ↦ τ' (f.toHomeomorph x)) ⁻¹' {M'.ι z}] x₀)
      (𝓝 (crsCutP c M (HomOver.landIdx q' z i (β (lv (M.φ x₀)))) x₀)) := by
  rw [preimage_crsP hM hz, nhdsWithin_iUnion]
  refine tendsto_iSup.2 fun ⟨b, hbA, hb⟩ ↦ ?_
  subst hb
  by_cases hx : x₀ ∈ closure (τ ⁻¹' {M.ι b})
  · have hcl := hx
    rw [M.closure_preimage_label hbA] at hcl
    have hbb : b ≤ lv (M.φ x₀) := hcl (OrdReal.leastVertex_mem _)
    obtain ⟨-, -, h3⟩ := HomOver.up_ret hcr hc hc' hbb hi
    have key : q.sheetHeight q.fh (c.ret b i) (M.φ x₀) =
        crsCutP c M (HomOver.landIdx q' (β b) i (β (lv (M.φ x₀)))) x₀ := by
      unfold crsCutP
      rw [← h3, sheetHeight_up hc (HomOver.dim_ret hcr hc' hi)
        (by rw [HomOver.proj_ret hcr]; exact hbb) fun c' hc'' ↦ OrdReal.leastVertex_le _ hc'']
    rw [← key]
    refine (((continuous_sheetHeight (p := q) (h := q.fh) _).comp
      M.isEmbedding.continuous).tendsto x₀).mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : τ x = M.ι b)
    rw [M.label] at hx
    rw [Function.comp_apply, crsCutP, M.injOn (M.leastVertex_mem x) hbA hx]
  · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hx]
    exact tendsto_bot

variable (q q' c M M' f) in
include hcr hc hM in
/-- **The coarsened family over a partial base**: the closed realization of `q` over the base
stratification pulled back from the target, with the cuts of the retained elements only. -/
def crsFamP :
    MeshFamily (fun x ↦ τ' (f.toHomeomorph x)) where
  lo _ := 0
  hi x := q.topHeight q.fh (M.φ x)
  loClosed _ := True
  hiClosed _ := True
  ncut := (fullStage q' hc' M').ncut
  cut _ i x := crsCutP c M i x
  lo_le_hi x := Finset.sum_nonneg fun _ hb ↦
    mul_nonneg (coords_pos hb).le (isHeight_fpos.nonneg _)
  closed_of_eq _ _ := ⟨trivial, trivial⟩
  cut_lt x {i j} hij hj := by
    rw [ncut_fullP hc' hM] at hj
    set b := lv (M.φ x)
    set e := c.ret b j
    have hpj : q.proj e = b := HomOver.proj_ret hcr b j
    have hpi := HomOver.proj_ret hcr b i
    have hj' : j < (q'.fcard (β (q.proj e)) + 1) / 2 := by rw [hpj]; exact hj
    have hi' : i < (q'.fcard (β (q.proj e)) + 1) / 2 := by rw [hpj]; omega
    have hlt := (HomOver.fpos_ret_lt_iff hcr hc hc' hi').2
      (by rw [show c.toFun e = c.toFun (c.ret (q.proj e) j) by rw [hpj],
        HomOver.fpos_map_ret hcr hc' hj']; omega)
    rw [hpj] at hlt
    change q.sheetHeight q.fh (c.ret b i) (M.φ x) < q.sheetHeight q.fh e (M.φ x)
    exact sheetHeight_lt_sheetHeight hc isHeight_fpos (hpi.trans hpj.symm)
      (HomOver.dim_ret hcr hc' (by omega)) (HomOver.dim_ret hcr hc' hj) hpj.symm
      (by unfold fh; exact_mod_cast hlt)
  cut_mem x {i} hi := by
    rw [ncut_fullP hc' hM] at hi
    have hy : ∀ c' ∈ (M.φ x).val.support, q.proj (c.ret (lv (M.φ x)) i) ≤ c' :=
      fun c' hc'' ↦ by rw [HomOver.proj_ret hcr]; exact OrdReal.leastVertex_le _ hc''
    refine ⟨(sheetHeight_nonneg isHeight_fpos _ _).lt_or_eq.imp id fun h ↦ ⟨trivial, h.symm⟩,
      (sheetHeight_le_topHeight hc isHeight_fpos (HomOver.dim_ret hcr hc' hi) hy).lt_or_eq.imp
        id fun h ↦ ⟨trivial, h⟩⟩
  lo_cut x _ := by
    rw [ncut_fullP hc' hM]
    refine ⟨by have := fcard_pos (p := q') (β (lv (M.φ x))); omega, ?_⟩
    change q.sheetHeight q.fh (c.ret (lv (M.φ x)) 0) (M.φ x) = 0
    rw [HomOver.ret_zero hcr hc hc', elt_zero_eq_fmin]
    exact sheetHeight_fmin hc fun c' hc'' ↦ OrdReal.leastVertex_le _ hc''
  hi_cut x _ := by
    rw [ncut_fullP hc' hM]
    refine ⟨by have := fcard_pos (p := q') (β (lv (M.φ x))); omega, ?_⟩
    change q.sheetHeight q.fh (c.ret (lv (M.φ x)) _) (M.φ x) = _
    rw [HomOver.ret_last hcr hc hc', elt_last_eq_fmax]
    exact sheetHeight_fmax hc fun c' hc'' ↦ OrdReal.leastVertex_le _ hc''
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := by
    refine Continuous.continuousOn ?_
    simp_rw [topHeight_eq_sum_univ]
    exact continuous_finsetSum _ fun b _ ↦
      (((continuous_apply b).comp OrdReal.continuous_coords).comp
        M.isEmbedding.continuous).mul continuous_const
  continuousOn_cut s i hi x hx := by
    have hx : τ' (f.toHomeomorph x) = s := hx
    rw [label_applyP hM] at hx
    subst hx
    rw [fullStage_ncut_ι (lv_mem' hM x)] at hi
    have := tendsto_crsCutP hcr hc hc' hM (lv_mem' hM x) hi x
    rwa [HomOver.landIdx_self hc' hi] at this

omit [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] in
include hM in
lemma closure_crsP {z : C'} (hz : z ∈ A') {x₀ : X}
    (hx : x₀ ∈ closure ((fun x ↦ τ' (f.toHomeomorph x)) ⁻¹' {M'.ι z})) :
    z ≤ β (lv (M.φ x₀)) := by
  have h : f.toHomeomorph x₀ ∈ closure (τ' ⁻¹' {M'.ι z}) := by
    change x₀ ∈ closure (f.toHomeomorph ⁻¹' (τ' ⁻¹' {M'.ι z})) at hx
    rw [← f.toHomeomorph.preimage_closure] at hx; exact hx
  rw [M'.closure_preimage_label hz] at h
  have := h (OrdReal.leastVertex_mem _)
  rwa [hM.leastVertex_apply] at this

omit [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] in
include hM in
lemma exists_of_nonemptyP {r : S'} (hr : ((fun x ↦ τ' (f.toHomeomorph x)) ⁻¹' {r}).Nonempty) :
    ∃ z ∈ A', M'.ι z = r := by
  obtain ⟨x, hx⟩ := hr
  exact ⟨_, lv_mem' hM x, (label_applyP hM x).symm.trans hx⟩

include hcr hc hc' hM in
/-- **The coarsened family has singular limits.** -/
theorem hasSingularLimits_crsFamP : (crsFamP q q' c hcr hc hc' M M' f hM).HasSingularLimits := by
  intro r i hi x₀ hx₀
  obtain ⟨z, hz, rfl⟩ := exists_of_nonemptyP hM (closure_nonempty_iff.1 ⟨x₀, hx₀⟩)
  have hi' : i < (q'.fcard z + 1) / 2 := by
    have h := hi
    change i < (fullStage q' hc' M').ncut (M'.ι z) at h
    rwa [fullStage_ncut_ι hz] at h
  obtain ⟨hm, -⟩ := HomOver.landIdx_spec hc' (closure_crsP hM hz hx₀) hi'
  refine ⟨HomOver.landIdx q' z i (β (lv (M.φ x₀))), ?_, tendsto_crsCutP hcr hc hc' hM hz hi' x₀⟩
  change _ < (fullStage q' hc' M').ncut (τ' (f.toHomeomorph x₀))
  rw [ncut_fullP hc' hM]
  exact hm

include hcr hc hc' hM in
theorem isClosedLim_crsFamP : (crsFamP q q' c hcr hc hc' M M' f hM).IsClosedLim where
  continuous_lo := continuous_const
  continuous_hi := by
    change Continuous fun x ↦ q.topHeight q.fh (M.φ x)
    simp_rw [topHeight_eq_sum_univ]
    exact continuous_finsetSum _ fun b _ ↦
      (((continuous_apply b).comp OrdReal.continuous_coords).comp
        M.isEmbedding.continuous).mul continuous_const
  closed _ := ⟨trivial, trivial⟩
  lim := hasSingularLimits_crsFamP hcr hc hc' hM

include hcr hc hc' hM in
/-- **Landing data of the coarsened family** against the closed realization of the target bundle
over the partial base. -/
theorem landData_crsFamP :
    LandData (crsFamP q q' c hcr hc hc' M M' f hM) (fullStage q' hc' M') f.pullHomeo where
  ncut _ := rfl
  land {r j} hj {x} hx _ hne := by
    obtain ⟨z, hz, rfl⟩ := exists_of_nonemptyP hM hne
    have hj' : j < (q'.fcard z + 1) / 2 := by
      have h := hj
      change j < (fullStage q' hc' M').ncut (M'.ι z) at h
      rwa [fullStage_ncut_ι hz] at h
    have hzz := closure_crsP hM hz hx
    obtain ⟨hm, hup⟩ := HomOver.landIdx_spec hc' hzz hj'
    set m := HomOver.landIdx q' z j (β (lv (M.φ x)))
    refine ⟨m, ?_, ?_, ?_⟩
    · change _ < (fullStage q' hc' M').ncut (τ' (f.toHomeomorph x))
      rw [ncut_fullP hc' hM]; exact hm
    · have : NeBot (𝓝[(fun x ↦ τ' (f.toHomeomorph x)) ⁻¹' {M'.ι z}] x) :=
        mem_closure_iff_nhdsWithin_neBot.1 hx
      exact (tendsto_crsCutP hcr hc hc' hM hz hj' x).limUnder_eq
    · change (fullStage q' hc' M').extendCut (M'.ι z) j (f.toHomeomorph x) = _
      have hx' : f.toHomeomorph x ∈ closure (τ' ⁻¹' {M'.ι z}) := by
        change x ∈ closure (f.toHomeomorph ⁻¹' (τ' ⁻¹' {M'.ι z})) at hx
        rw [← f.toHomeomorph.preimage_closure] at hx; exact hx
      have : NeBot (𝓝[τ' ⁻¹' {M'.ι z}] (f.toHomeomorph x)) :=
        mem_closure_iff_nhdsWithin_neBot.1 hx'
      have hg : Continuous fun y ↦ q'.sheetHeight q'.fh (q'.elt z (2 * j)) (M'.φ y) :=
        (continuous_sheetHeight (p := q') (h := q'.fh) _).comp M'.isEmbedding.continuous
      have ht : Tendsto ((fullStage q' hc' M').cut (M'.ι z) j) (𝓝[τ' ⁻¹' {M'.ι z}]
          (f.toHomeomorph x)) (𝓝 (q'.sheetHeight q'.fh (q'.elt z (2 * j))
            (M'.φ (f.toHomeomorph x)))) := by
        refine ((hg.tendsto _).mono_left nhdsWithin_le_nhds).congr' (Eventually.of_forall
          fun y ↦ ?_)
        exact (fullStage_cut_ι hz j y).symm
      change limUnder _ _ = _
      rw [ht.limUnder_eq, fullStage_cut]
      change _ = q'.sheetHeight q'.fh (q'.elt (lv (M'.φ (f.toHomeomorph x))) (2 * m))
        (M'.φ (f.toHomeomorph x))
      rw [hM.leastVertex_apply, ← hup,
        sheetHeight_up hc' (dim_elt_two_mul hc' hj') (by rw [proj_elt]; exact hzz)
          fun c' hc'' ↦ by rw [← hM.leastVertex_apply]; exact OrdReal.leastVertex_le _ hc'']

variable [Fintype D]

include hcr hc hc' hM in
/-- **Heights of the coarsened family**: on the point realizing `e`, the height is that of the
image `c e`: `fpos (c e) + 1`. -/
theorem height_crsFamP (z : (fullStage q hc M).total) :
    (crsFamP q q' c hcr hc hc' M M' f hM).height z.1.1 z.1.2 =
      q'.fpos (c.toFun (lv (genPt q M univ hc (isOldPart_univ q A) z))) + 1 := by
  have hb0 := fullStage_leastVertex (q := q) (hc := hc) (M := M) z
  have hF0 := fullStage_height (q := q) (hc := hc) (M := M) z
  set x := z.1.1
  set y := z.1.2
  set e₀ := lv (genPt q M univ hc (isOldPart_univ q A) z)
  set F := fullStage q hc M
  set G := crsFamP q q' c hcr hc hc' M M' f hM
  have hb : lv (M.φ x) = q.proj e₀ := hb0
  have hF : F.height x y = q.fpos e₀ + 1 := hF0
  set j := q'.fpos (c.toFun e₀)
  have hj : j < q'.fcard (β (q.proj e₀)) := by
    have := fpos_lt (p := q') (c.toFun e₀); rwa [c.proj_toFun] at this
  have hodd := fmax_fcard_odd hc' (β (q.proj e₀))
  set ns := (q'.fcard (β (q.proj e₀)) + 1) / 2
  have hn : G.ncut (τ' (f.toHomeomorph x)) = ns := by
    change (fullStage q' hc' M').ncut (τ' (f.toHomeomorph x)) = _
    rw [ncut_fullP hc' hM, hb]
  have hFn : F.ncut (τ x) = (q.fcard (q.proj e₀) + 1) / 2 := by rw [fullStage_ncut, hb]
  have hcut (i : ℕ) (hi : i < ns) :
      G.cut (τ' (f.toHomeomorph x)) i x =
        F.cut (τ x) (q.fpos (c.ret (q.proj e₀) i) / 2) x ∧
      q.fpos (c.ret (q.proj e₀) i) / 2 < F.ncut (τ x) ∧
      2 * (q.fpos (c.ret (q.proj e₀) i) / 2) = q.fpos (c.ret (q.proj e₀) i) := by
    set r := c.ret (q.proj e₀) i
    have hr : q.proj r = q.proj e₀ := HomOver.proj_ret hcr _ _
    have hrd : q.dim r = 0 := HomOver.dim_ret hcr hc' hi
    have hmod := dim_eq_fpos_mod (p := q) r (hc _)
    rw [hrd] at hmod
    simp only [Fin.val_zero] at hmod
    have hlt := fpos_lt (p := q) r
    rw [hr] at hlt
    have h2 : 2 * (q.fpos r / 2) = q.fpos r := by omega
    refine ⟨?_, by rw [hFn]; omega, h2⟩
    rw [fullStage_cut, hb, h2]
    change q.sheetHeight q.fh (c.ret (lv (M.φ x)) i) (M.φ x) = _
    rw [hb]
    conv_rhs => rw [← hr, elt_fpos]
  have hlt (i : ℕ) (hi : i < ns) : G.cut (τ' (f.toHomeomorph x)) i x < y ↔ 2 * i < j := by
    obtain ⟨h1, h2, h3⟩ := hcut i hi
    rw [h1, ← not_le, F.le_cut_iff_height h2, hF, not_le,
      ← HomOver.fpos_ret_lt_iff hcr hc hc' hi]
    omega
  have heq (i : ℕ) (hi : i < ns) : G.cut (τ' (f.toHomeomorph x)) i x = y ↔ 2 * i = j := by
    obtain ⟨h1, h2, h3⟩ := hcut i hi
    rw [h1, ← HomOver.ret_eq_iff hcr hc hc' hi, eq_comm, ← F.height_eq_odd_iff.trans
      (and_iff_right h2), hF, h3]
    constructor
    · intro h
      exact eq_of_fpos_eq (HomOver.proj_ret hcr _ _) (by omega)
    · intro h; rw [h]
  have hbelow : G.below x y = (j + 1) / 2 := by
    unfold below
    rw [hn]
    rw [Finset.filter_congr fun i hi ↦ hlt i (Finset.mem_range.1 hi)]
    rw [show (Finset.range ns).filter (fun i ↦ 2 * i < j) = Finset.range ((j + 1) / 2) by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    exact Finset.card_range _
  have hmem : y ∈ G.cutSet x ↔ j % 2 = 0 := by
    rw [mem_cutSet, hn]
    constructor
    · rintro ⟨i, hi, h⟩; have := (heq i hi).1 h; omega
    · intro h; exact ⟨j / 2, by omega, (heq _ (by omega)).2 (by omega)⟩
  unfold height
  rw [hbelow]
  split_ifs with h
  · have := hmem.1 h; omega
  · have := mt hmem.2 h; omega

omit [Fintype D] in
lemma total_crsFamP :
    (fullStage q hc M).total = (crsFamP q q' c hcr hc hc' M M' f hM).total := by
  ext ⟨x, t⟩
  change t ∈ (fullStage q hc M).supp x ↔ t ∈ (crsFamP q q' c hcr hc hc' M M' f hM).supp x
  rw [mem_supp_genStage]
  change _ ↔ (0 < t ∨ (True ∧ t = 0)) ∧ (t < q.topHeight q.fh (M.φ x) ∨
    (True ∧ t = q.topHeight q.fh (M.φ x)))
  simp

variable [Fintype D'] (hA' : IsLowerSet A')

include hA' in
/-- **The stage homeomorphism over a partial base**: the bundle isomorphism between the coarsened
family and the closed realization of the target bundle, over `f`. -/
def crsHomeoP : (fullStage q hc M).total ≃ₜ (fullStage q' hc' M').total :=
  (Homeomorph.setCongr (total_crsFamP hcr hc hc' hM)).trans
    (kappaPHomeo (F := crsFamP q q' c hcr hc hc' M M' f hM) (isClosedLim_crsFamP hcr hc hc' hM)
      isClosedLim_fullStage f.pullHomeo (landData_crsFamP hcr hc hc' hM) hA' M'
      globalCuts_fullStage)

omit [Fintype D] in
lemma crsHomeoP_fst (z : (fullStage q hc M).total) :
    (crsHomeoP hcr hc hc' hM hA' z).1.1 = f.toHomeomorph z.1.1 := rfl

omit [Fintype D] in
lemma crsHomeoP_strictMono {z z' : (fullStage q hc M).total} (hb : z.1.1 = z'.1.1)
    (hlt : z.1.2 < z'.1.2) :
    (crsHomeoP hcr hc hc' hM hA' z).1.2 < (crsHomeoP hcr hc hc' hM hA' z').1.2 :=
  kappaP_strictMono (F := crsFamP q q' c hcr hc hc' M M' f hM) _ _ _ _ _ _ _
    (q := ⟨z.1, by rw [← total_crsFamP hcr hc hc' hM]; exact z.2⟩)
    (q' := ⟨z'.1, by rw [← total_crsFamP hcr hc hc' hM]; exact z'.2⟩) hb hlt

/-- **The stage homeomorphism carries the cell of `e` into the cell of `c e`.** -/
theorem leastVertex_crsHomeoP (z : (fullStage q hc M).total) :
    lv (genPt q' M' univ hc' (isOldPart_univ q' A') (crsHomeoP hcr hc hc' hM hA' z)) =
      c.toFun (lv (genPt q M univ hc (isOldPart_univ q A) z)) := by
  set w := crsHomeoP hcr hc hc' hM hA' z
  have h1 := fullStage_height (q := q') (hc := hc') (M := M') w
  have h2 : (fullStage q' hc' M').height w.1.1 w.1.2 =
      (crsFamP q q' c hcr hc hc' M M' f hM).height z.1.1 z.1.2 :=
    height_kappaP (F := crsFamP q q' c hcr hc hc' M M' f hM) _ _ _ _ _ _ _
      ⟨z.1, by rw [← total_crsFamP hcr hc hc' hM]; exact z.2⟩
  rw [height_crsFamP hcr hc hc' hM z] at h2
  have h3 := fullStage_leastVertex (q := q') (hc := hc') (M := M') w
  have h4 := fullStage_leastVertex (q := q) (hc := hc) (M := M) z
  rw [show w.1.1 = f.toHomeomorph z.1.1 from rfl, hM.leastVertex_apply, h4,
    ← c.proj_toFun] at h3
  exact eq_of_fpos_eq h3.symm (by omega)

variable {O : Set D} {O' : Set D'} (hO : IsOldPart q A O) (hO' : IsOldPart q' A' O')
  (hold : ∀ e, q.proj e ∈ A → (c.toFun e ∈ O' ↔ e ∈ O))

omit [Fintype D'] in
lemma proj_mem_full (z : (fullStage q hc M).total) :
    q.proj (lv (genPt q M univ hc (isOldPart_univ q A) z)) ∈ A := by
  rw [← fullStage_leastVertex]; exact M.leastVertex_mem _

include hcr hc hc' hM hA' hO hO' hold in
/-- **The stage homeomorphism of the realizations restricted to old elements.** -/
def crsHomeoOld : (genStage q M O hc hO).total ≃ₜ (genStage q' M' O' hc' hO').total :=
  homeoRestrict (total_subset_full hO) (total_subset_full hO') (crsHomeoP hcr hc hc' hM hA')
    (fun z hz ↦ by
      rw [mem_old_iff hO', leastVertex_crsHomeoP,
        hold _ (proj_mem_full hc ⟨z, total_subset_full hO hz⟩)]
      exact (mem_old_iff hO ⟨z, total_subset_full hO hz⟩).1 hz)
    (fun w hw ↦ by
      set z := (crsHomeoP hcr hc hc' hM hA').symm ⟨w, total_subset_full hO' hw⟩
      rw [mem_old_iff hO, ← hold _ (proj_mem_full hc z), ← leastVertex_crsHomeoP hcr hc hc' hM hA',
        Homeomorph.apply_symm_apply]
      exact (mem_old_iff hO' ⟨w, total_subset_full hO' hw⟩).1 hw)

include hcr hc hc' hM hA' hO hO' hold in
lemma crsHomeoOld_val (z : (genStage q M O hc hO).total) :
    (crsHomeoOld hcr hc hc' hM hA' hO hO' hold z).1 =
      (crsHomeoP hcr hc hc' hM hA' ⟨z.1, total_subset_full hO z.2⟩).1 := rfl

include hcr hc hc' hM hA' hO hO' hold in
/-- The stage homeomorphism of the old parts carries the cell of `e` into the cell of `c e`. -/
theorem leastVertex_crsHomeoOld (z : (genStage q M O hc hO).total) :
    lv (genPt q' M' O' hc' hO' (crsHomeoOld hcr hc hc' hM hA' hO hO' hold z)) =
      c.toFun (lv (genPt q M O hc hO z)) :=
  leastVertex_crsHomeoP hcr hc hc' hM hA' ⟨z.1, total_subset_full hO z.2⟩

include hcr hc hc' hM hA' hO hO' hold in
/-- **The one-stage mesh coarsening over a partial base**: the stage homeomorphism of the old
parts, with the label map sending the sheet of `e` to the sheet of `c e`. -/
def crsStageP : CrsMap (genStage q M O hc hO).tot (genStage q' M' O' hc' hO').tot where
  toHomeomorph := crsHomeoOld hcr hc hc' hM hA' hO hO' hold
  lab t := (genCellModel q M O hc hO).lift (fun e ↦ genLabel q' M' O' (c.toFun e)) (f.lab t.1, 0) t
  comm z := by
    rw [(genCellModel q M O hc hO).lift_label, (genCellModel q' M' O' hc' hO').label]
    change genLabel q' M' O' (lv (genPt q' M' O' hc' hO' _)) = _
    rw [leastVertex_crsHomeoOld]
    rfl

include hcr hc hc' hM hA' hO hO' hold in
/-- The one-stage mesh coarsening over a partial base as a map of 1-mesh families over `f`. -/
def crsStagePHom : Hom (genStage q M O hc hO) (genStage q' M' O' hc' hO') f.toStratMap where
  toStratMap := (crsStageP hcr hc hc' hM hA' hO hO' hold).toStratMap
  fst _ := rfl
  mono z z' hb hle := by
    rcases hle.lt_or_eq with hlt | heq
    · exact (crsHomeoP_strictMono hcr hc hc' hM hA' (z := ⟨z.1, total_subset_full hO z.2⟩)
        (z' := ⟨z'.1, total_subset_full hO z'.2⟩) hb hlt).le
    · have : z = z' := Subtype.ext (Prod.ext hb heq)
      rw [this]

include hcr hc hc' hM hA' hO hO' hold in
/-- The one-stage mesh coarsening over a partial base is compatible with the partial cellular
models of the realizations, over `c`. -/
theorem crsStageP_compat :
    (genCellModel q M O hc hO).CrsCompat (genCellModel q' M' O' hc' hO')
      (crsStageP hcr hc hc' hM hA' hO hO' hold) c.toFun where
  leastVertex_apply z := leastVertex_crsHomeoOld hcr hc hc' hM hA' hO hO' hold z
  lab_ι e he := (genCellModel q M O hc hO).lift_ι (fun e ↦ genLabel q' M' O' (c.toFun e))
    (f.lab ((genCellModel q M O hc hO).ι e).1, 0) he

end CrsP

end MeshFamily

end FCT.Mesh

/-! ### The completed coarsening of a completed stage -/

namespace FCT.Truss.Bundle

universe w

section CrsStageMap

variable {B E B' E' C C' : Type w} [PartialOrder B] [PartialOrder E] [PartialOrder B']
  [PartialOrder E'] [PartialOrder C] [PartialOrder C'] {p : Bundle B E} {p' : Bundle B' E'}
  {α : B →o B'} (c : p.HomOver p' α) (hc : ∀ x, (c.fib x).IsEndSurj) {r : C →o B}
  {r' : C' →o B'} {β : C →o C'} (hβ : ∀ z, r' (β z) = α (r z))

/-- **The completed coarsening of completed stages** (DD arXiv Obs 4.124, one stage): the
completion of the pullback of a fibrewise endpoint-preserving coarsening `c` along a map `β` of
completed bases compatible with the retractions. -/
def HomOver.crsStageMap : (p.stage r).HomOver (p'.stage r') β :=
  (c.pull r r' β hβ).cpl (HomOver.pull_fib_isEndSurj c hc r r' β hβ)

theorem HomOver.crsStageMap_fib_isEndSurj (x : C) : ((c.crsStageMap hc hβ).fib x).IsEndSurj :=
  HomOver.cpl_fib_isEndSurj _ _ x

theorem HomOver.isCoarsening_crsStageMap (hc : ∀ x, (c.fib x).IsEPC) :
    (c.crsStageMap (fun x ↦ (hc x).isEndSurj) hβ).IsCoarsening :=
  HomOver.cpl_isCoarsening _ (HomOver.pull_fib_isEPC c hc r r' β hβ)

theorem HomOver.crsStageMap_fib_isEPC (hc : ∀ x, (c.fib x).IsEPC) (x : C) :
    ((c.crsStageMap (fun x ↦ (hc x).isEndSurj) hβ).fib x).IsEPC :=
  HomOver.cpl_fib_isEPC _ (HomOver.pull_fib_isEPC c hc r r' β hβ) x

/-- Old elements go along `c`. -/
lemma HomOver.crsStageMap_stageIncl {i : B →o C} {i' : B' →o C'} (hri : ∀ x, r (i x) = x)
    (hri' : ∀ x, r' (i' x) = x) (hβi : ∀ x, β (i x) = i' (α x)) (f : E) :
    (c.crsStageMap hc hβ).toFun (p.stageIncl r i hri f) = p'.stageIncl r' i' hri' (c.toFun f) := by
  change (c.pull r r' β hβ).cplFun (HomOver.pull_fib_isEndSurj c hc r r' β hβ)
    ((p.pullback r).cplIncl _) = _
  rw [HomOver.cplFun_cplIncl]
  change (p'.pullback r').cplIncl _ = (p'.pullback r').cplIncl _
  congr 1
  apply Subtype.ext
  rw [HomOver.pull_toFun]
  change (β (i (p.proj f)), c.toFun f) = (i' (p'.proj (c.toFun f)), c.toFun f)
  rw [hβi, c.proj_toFun]

/-- The completed coarsening commutes with the retractions. -/
lemma HomOver.stageRetr_crsStageMap (z : (p.pullback r).CplTot) :
    p'.stageRetr r' ((c.crsStageMap hc hβ).toFun z) = c.toFun (p.stageRetr r z) := by
  change ((p'.pullback r').cplRetr
    ((c.pull r r' β hβ).cplFun (HomOver.pull_fib_isEndSurj c hc r r' β hβ) z)).1.2 = _
  rw [HomOver.cplRetr_cplFun]
  rfl

/-- **New elements have new images**, given the same for the completed bases. -/
lemma HomOver.mem_range_of_crsStageMap {i : B →o C} {i' : B' →o C'} (hri : ∀ x, r (i x) = x)
    (hri' : ∀ x, r' (i' x) = x) (hnew : ∀ y, β y ∈ range i' → y ∈ range i)
    {z : (p.pullback r).CplTot}
    (h : (c.crsStageMap hc hβ).toFun z ∈ range (p'.stageIncl r' i' hri')) :
    z ∈ range (p.stageIncl r i hri) := by
  rw [mem_range_stageIncl_iff] at h ⊢
  obtain ⟨g', hg', hgi⟩ := h
  have hz : z ∈ range (p.pullback r).cplIncl := by
    rw [← HomOver.cplFun_preimage_range (c.pull r r' β hβ)
      (HomOver.pull_fib_isEndSurj c hc r r' β hβ)]
    exact ⟨g', hg'.symm⟩
  obtain ⟨g, rfl⟩ := hz
  refine ⟨g, rfl, hnew _ ?_⟩
  change (c.pull r r' β hβ).cplFun (HomOver.pull_fib_isEndSurj c hc r r' β hβ)
    ((p.pullback r).cplIncl g) = _ at hg'
  rw [HomOver.cplFun_cplIncl] at hg'
  have := cplIncl_injective hg'
  rw [← this] at hgi
  exact hgi

end CrsStageMap

end FCT.Truss.Bundle

/-! ### Endpoint preservation for towers -/

namespace FCT.Truss.Tower

universe u

/-- A map of truss towers is **endpoint-preserving** if it is so on every level: every fibre map
keeps singular endpoints singular. -/
def Hom.IsEndPres : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → T.Hom T' α → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ => c.IsEndPres ∧ Hom.IsEndPres h

end FCT.Truss.Tower

/-! ### Stages and towers -/

namespace FCT.Mesh

open FCT.Truss FCT.Truss.Bundle MeshFamily

universe u v w

section Stage

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {X' : Type u} [TopologicalSpace X'] {S' : Type v} {τ' : X' → S'}
  {B E B' E' C C' : Type w} [PartialOrder B] [PartialOrder E] [PartialOrder B'] [PartialOrder E']
  [PartialOrder C] [PartialOrder C'] [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
  {p : Bundle B E} {p' : Bundle B' E'} {α : B →o B'} {c : p.HomOver p' α}
  (hc : ∀ x, (c.fib x).IsEPC)
  {r : C →o B} {i : B →o C} (hri : ∀ x, r (i x) = x)
  {r' : C' →o B'} {i' : B' →o C'} (hri' : ∀ x, r' (i' x) = x)
  {β : C →o C'} (hβr : ∀ z, r' (β z) = α (r z)) (hβi : ∀ x, β (i x) = i' (α x))
  (hnew : ∀ y, β y ∈ range i' → y ∈ range i)
  {M : PCellModel τ C (range i)} {M' : PCellModel τ' C' (range i')} {f : CrsMap τ τ'}
  (hM : M.CrsCompat M' f β) (hA' : IsLowerSet (range i'))

omit [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] in
include hβi hnew in
/-- The completed coarsening keeps old and new elements apart. -/
lemma hold_crsStageMap (e : (p.pullback r).CplTot) (_ : (p.stage r).proj e ∈ range i) :
    (c.crsStageMap (fun x ↦ (hc x).isEndSurj) hβr).toFun e ∈ range (p'.stageIncl r' i' hri') ↔
      e ∈ range (p.stageIncl r i hri) :=
  ⟨c.mem_range_of_crsStageMap (fun x ↦ (hc x).isEndSurj) hβr hri hri' hnew, by
    rintro ⟨f, rfl⟩
    rw [c.crsStageMap_stageIncl (fun x ↦ (hc x).isEndSurj) hβr hri hri' hβi]
    exact ⟨_, rfl⟩⟩

variable [Fintype (p.pullback r).CplTot] [Fintype (p'.pullback r').CplTot]

include hβi hnew hM hA' in
/-- **The one-stage mesh coarsening of general stages** (DD arXiv Constr 4.125, one stage): the
homeomorphism of the closed realizations over the partial bases realizing the completed
coarsening, restricted to the old elements. -/
def stageCrs : CrsMap (stageMesh p r hri M).tot (stageMesh p' r' hri' M').tot :=
  crsStageP (c := c.crsStageMap (fun x ↦ (hc x).isEndSurj) hβr)
    (c.isCoarsening_crsStageMap hβr hc)
    (fun y ↦ p.stage_fibre_isClosed y) (fun y ↦ p'.stage_fibre_isClosed y) hM hA'
    (isOldPart_stage p hri) (isOldPart_stage p' hri') (hold_crsStageMap hc hri hri' hβr hβi hnew)

include hβi hnew hM hA' in
/-- The one-stage mesh coarsening of general stages as a map of 1-mesh families over `f`. -/
def stageCrsHom : MeshFamily.Hom (stageMesh p r hri M) (stageMesh p' r' hri' M') f.toStratMap :=
  crsStagePHom (c := c.crsStageMap (fun x ↦ (hc x).isEndSurj) hβr)
    (c.isCoarsening_crsStageMap hβr hc)
    (fun y ↦ p.stage_fibre_isClosed y) (fun y ↦ p'.stage_fibre_isClosed y) hM hA'
    (isOldPart_stage p hri) (isOldPart_stage p' hri') (hold_crsStageMap hc hri hri' hβr hβi hnew)

lemma stageCrsHom_toStratMap :
    (stageCrsHom hc hri hri' hβr hβi hnew hM hA').toStratMap =
      (stageCrs hc hri hri' hβr hβi hnew hM hA').toStratMap := rfl

/-- The one-stage mesh coarsening of general stages is compatible with the partial cellular
models of the realized stages, over the completed coarsening. -/
theorem stageCrs_compat :
    (stageModel p r hri M).CrsCompat (stageModel p' r' hri' M')
      (stageCrs hc hri hri' hβr hβi hnew hM hA')
      (c.crsStageMap (fun x ↦ (hc x).isEndSurj) hβr).toFun :=
  have h := crsStageP_compat (c := c.crsStageMap (fun x ↦ (hc x).isEndSurj) hβr)
    (c.isCoarsening_crsStageMap hβr hc)
    (fun y ↦ p.stage_fibre_isClosed y) (fun y ↦ p'.stage_fibre_isClosed y) hM hA'
    (isOldPart_stage p hri) (isOldPart_stage p' hri') (hold_crsStageMap hc hri hri' hβr hβi hnew)
  ⟨h.leastVertex_apply, fun a ha ↦ h.lab_ι a ⟨ha, range_stageIncl_subset p hri ha⟩⟩

end Stage

/-! ### Towers -/

/-- **The mesh coarsening realizing a coarsening of general truss towers** (DD arXiv Constr 4.125)
over partial cellular models of completed bases compatible with the completed base map `β`: the
tower of one-stage mesh coarsenings of general stages.  The coarsening is endpoint-preserving, and
the target has monotone regular ends below the top (`Tower.RegEndsMono`), so that its old cells are
downward closed in every completed stage. -/
def CrsMshGenAux : {n : ℕ} → {B B' : PartOrd.{w}} → {T : Truss.Tower n B} →
    {T' : Truss.Tower n B'} → {α : B →o B'} → (c : T.Hom T' α) → c.IsCoarsening →
    c.IsEndPres → T'.RegEndsMono →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → {i : B →o C} →
    {r : C →o B} → (hri : ∀ x, r (i x) = x) →
    {C' : Type w} → [PartialOrder C'] → [Fintype C'] → [DecidableEq C'] → {i' : B' →o C'} →
    {r' : C' →o B'} → (hri' : ∀ x, r' (i' x) = x) →
    {β : C →o C'} → (∀ z, r' (β z) = α (r z)) → (∀ x, β (i x) = i' (α x)) →
    (∀ y, β y ∈ range i' → y ∈ range i) → (n ≠ 0 → IsLowerSet (range i')) →
    {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    {M : PCellModel τ C (range i)} →
    {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} → {τ' : X' → S'} →
    {M' : PCellModel τ' C' (range i')} → {f : CrsMap τ τ'} → M.CrsCompat M' f β →
    (CMshGenAux T i r hri M).Hom (CMshGenAux T' i' r' hri' M') f.toStratMap
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | n + 1, _, _, ⟨_, p, _⟩, ⟨_, p', _⟩, _, ⟨c, h⟩, ⟨hcr, hh⟩, ⟨hep, he⟩, ⟨hrp, hrt⟩, _, _, _,
    _, _, r, hri, _, _, _, _, i', r', hri', _, hβr, hβi, hnew, hA', _, _, _, _, _, _, _, _, _, _,
    _, hM =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    letI := (p'.stage r').fintypeTotal
    letI : DecidableEq (p'.pullback r').CplTot := Classical.decEq _
    have hc : ∀ x, (c.fib x).IsEPC := fun x ↦ ⟨hcr x, hep x⟩
    have hA : IsLowerSet (range i') := hA' (Nat.succ_ne_zero n)
    ⟨stageCrsHom hc hri hri' hβr hβi hnew hM hA,
      CrsMshGenAux h hh he hrt (stageRetr_stageIncl p hri) (stageRetr_stageIncl p' hri')
        (c.stageRetr_crsStageMap (fun x ↦ (hc x).isEndSurj) hβr)
        (c.crsStageMap_stageIncl (fun x ↦ (hc x).isEndSurj) hβr hri hri' hβi)
        (fun _ ↦ c.mem_range_of_crsStageMap (fun x ↦ (hc x).isEndSurj) hβr hri hri' hnew)
        (fun hn ↦ isLowerSet_range_stageIncl_of_regEndsMono (p := p') hri' hA (hrp hn))
        (stageCrs_compat hc hri hri' hβr hβi hnew hM hA)⟩

/-- **The realization is a mesh coarsening**: on every level its map of total spaces is a
homeomorphism. -/
theorem isCoarsening_CrsMshGenAux : {n : ℕ} → {B B' : PartOrd.{w}} → {T : Truss.Tower n B} →
    {T' : Truss.Tower n B'} → {α : B →o B'} → (c : T.Hom T' α) → (hcc : c.IsCoarsening) →
    (hep : c.IsEndPres) → (hreg : T'.RegEndsMono) →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → {i : B →o C} →
    {r : C →o B} → (hri : ∀ x, r (i x) = x) →
    {C' : Type w} → [PartialOrder C'] → [Fintype C'] → [DecidableEq C'] → {i' : B' →o C'} →
    {r' : C' →o B'} → (hri' : ∀ x, r' (i' x) = x) →
    {β : C →o C'} → (hβr : ∀ z, r' (β z) = α (r z)) → (hβi : ∀ x, β (i x) = i' (α x)) →
    (hnew : ∀ y, β y ∈ range i' → y ∈ range i) → (hA' : n ≠ 0 → IsLowerSet (range i')) →
    {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    {M : PCellModel τ C (range i)} →
    {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} → {τ' : X' → S'} →
    {M' : PCellModel τ' C' (range i')} → {f : CrsMap τ τ'} → (hM : M.CrsCompat M' f β) →
    (CrsMshGenAux c hcc hep hreg hri hri' hβr hβi hnew hA' hM).IsCoarsening
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _ => trivial
  | n + 1, _, _, ⟨_, p, _⟩, ⟨_, p', _⟩, _, ⟨c, h⟩, ⟨hcr, hh⟩, ⟨hep, he⟩, ⟨hrp, hrt⟩, _, _, _,
    _, _, r, hri, _, _, _, _, i', r', hri', _, hβr, hβi, hnew, hA', _, _, _, _, _, _, _, _, _, _,
    _, hM =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    letI := (p'.stage r').fintypeTotal
    letI : DecidableEq (p'.pullback r').CplTot := Classical.decEq _
    have hc : ∀ x, (c.fib x).IsEPC := fun x ↦ ⟨hcr x, hep x⟩
    have hA : IsLowerSet (range i') := hA' (Nat.succ_ne_zero n)
    ⟨⟨(stageCrs hc hri hri' hβr hβi hnew hM hA).toHomeomorph, fun _ ↦ rfl⟩,
      isCoarsening_CrsMshGenAux h hh he hrt (stageRetr_stageIncl p hri)
        (stageRetr_stageIncl p' hri') (c.stageRetr_crsStageMap (fun x ↦ (hc x).isEndSurj) hβr)
        (c.crsStageMap_stageIncl (fun x ↦ (hc x).isEndSurj) hβr hri hri' hβi)
        (fun _ ↦ c.mem_range_of_crsStageMap (fun x ↦ (hc x).isEndSurj) hβr hri hri' hnew)
        (fun hn ↦ isLowerSet_range_stageIncl_of_regEndsMono (p := p') hri' hA (hrp hn))
        (stageCrs_compat hc hri hri' hβr hβi hnew hM hA)⟩

/-- **The entrance path truss map of the realization is the coarsening** (DD arXiv Constr 4.125,
`ETrs (CrsMsh c) = c`): through the isomorphisms `ETrs (CMsh T) ≅ T`, over compatible partial
cellular models. -/
theorem isNatSq_etrsCrsMshGenAux : {n : ℕ} → {B B' : PartOrd.{w}} → {T : Truss.Tower n B} →
    {T' : Truss.Tower n B'} → {α : B →o B'} → (c : T.Hom T' α) → (hcc : c.IsCoarsening) →
    (hep : c.IsEndPres) → (hreg : T'.RegEndsMono) →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → {i : B →o C} →
    {r : C →o B} → (hri : ∀ x, r (i x) = x) →
    {C' : Type w} → [PartialOrder C'] → [Fintype C'] → [DecidableEq C'] → {i' : B' →o C'} →
    {r' : C' →o B'} → (hri' : ∀ x, r' (i' x) = x) →
    {β : C →o C'} → (hβr : ∀ z, r' (β z) = α (r z)) → (hβi : ∀ x, β (i x) = i' (α x)) →
    (hnew : ∀ y, β y ∈ range i' → y ∈ range i) → (hA' : n ≠ 0 → IsLowerSet (range i')) →
    {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    {M : PCellModel τ C (range i)} →
    {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} → {τ' : X' → S'} →
    {M' : PCellModel τ' C' (range i')} → {f : CrsMap τ τ'} → (hM : M.CrsCompat M' f β) →
    [Fact (IsEntrAntisymm τ)] → [Fact (IsEntrAntisymm τ')] →
    (hΦ : (CMshGenAux T i r hri M).HasEntrBundles) →
    (hΦ' : (CMshGenAux T' i' r' hri' M').HasEntrBundles) →
    Tower.Hom.IsNatSq
      (ETrsGen.map hΦ hΦ' (CrsMshGenAux c hcc hep hreg hri hri' hβr hβi hnew hA' hM))
      (etrsCMshGenAuxIso T i r hri M) (etrsCMshGenAuxIso T' i' r' hri' M') c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | n + 1, _, _, ⟨E, p, _⟩, ⟨E', p', _⟩, _, ⟨c, h⟩, ⟨hcr, hh⟩, ⟨hep, he⟩, ⟨hrp, hrt⟩, _, _, _,
    _, i, r, hri, _, _, _, _, i', r', hri', _, hβr, hβi, hnew, hA', _, _, _, _, M, _, _, _, _, M',
    _, hM, _, _, ⟨_, hΦ⟩, ⟨_, hΦ'⟩ => by
    let _ := (p.stage r).fintypeTotal
    let _ : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    let _ := (p'.stage r').fintypeTotal
    let _ : DecidableEq (p'.pullback r').CplTot := Classical.decEq _
    have hc : ∀ x, (c.fib x).IsEPC := fun x ↦ ⟨hcr x, hep x⟩
    have hA : IsLowerSet (range i') := hA' (Nat.succ_ne_zero n)
    refine ⟨fun e ↦ ?_, isNatSq_etrsCrsMshGenAux h hh he hrt (stageRetr_stageIncl p hri)
      (stageRetr_stageIncl p' hri') (c.stageRetr_crsStageMap (fun x ↦ (hc x).isEndSurj) hβr)
      (c.crsStageMap_stageIncl (fun x ↦ (hc x).isEndSurj) hβr hri hri' hβi)
      (fun _ ↦ c.mem_range_of_crsStageMap (fun x ↦ (hc x).isEndSurj) hβr hri hri' hnew)
      (fun hn ↦ isLowerSet_range_stageIncl_of_regEndsMono (p := p') hri' hA (hrp hn))
      (stageCrs_compat hc hri hri' hβr hβi hnew hM hA) hΦ hΦ'⟩
    set k := stageCrsHom hc hri hri' hβr hβi hnew hM hA
    have hk := stageCrs_compat hc hri hri' hβr hβi hnew hM hA
    change p'.stageRetr r' ((stageModel p' r' hri' M').cell (k.toStratMap.fpos e)) =
      c.toFun (p.stageRetr r ((stageModel p r hri M).cell e))
    have hmem : (c.crsStageMap (fun x ↦ (hc x).isEndSurj) hβr).toFun
        ((stageModel p r hri M).cell e) ∈
        range (p'.stageIncl r' i' hri') := by
      obtain ⟨g, hg⟩ := ((stageModel p r hri M).cell e).2
      rw [← hg, c.crsStageMap_stageIncl (fun x ↦ (hc x).isEndSurj) hβr hri hri' hβi]
      exact ⟨_, rfl⟩
    have hcell : ((stageModel p' r' hri' M').cell (k.toStratMap.fpos e) : _) =
        (c.crsStageMap (fun x ↦ (hc x).isEndSurj) hβr).toFun ((stageModel p r hri M).cell e) := by
      refine (stageModel p' r' hri' M').cell_eq hmem ?_
      change _ = k.lab e.1
      conv_rhs => rw [← (stageModel p r hri M).ι_cell e]
      exact (hk.lab_ι _ ((stageModel p r hri M).cell e).2).symm
    rw [hcell, c.stageRetr_crsStageMap (fun x ↦ (hc x).isEndSurj) hβr]

/-- The point model is compatible with the identity. -/
lemma PCellModel.crsCompat_pointModel :
    pointModel.{0, 0, 0}.toPCell.CrsCompat pointModel.{0, 0, 0}.toPCell
      (CrsMap.refl pointStrat) OrderHom.id where
  leastVertex_apply _ := rfl
  lab_ι _ _ := rfl

/-- **The mesh coarsening `CrsMsh c : CMsh T → CMsh S`** realizing an endpoint-preserving
coarsening `c` of general `n`-trusses whose target has monotone regular ends below the top
(DD arXiv Constr 4.125). -/
def CrsMshGen {n : ℕ} {T T' : Truss.Tower n (PartOrd.of PUnit.{1})} (c : T.Hom T' OrderHom.id)
    (hcc : c.IsCoarsening) (hep : c.IsEndPres) (hreg : T'.RegEndsMono) :
    (CMshGen T).Hom (CMshGen T') (StratMap.id pointStrat) :=
  CrsMshGenAux c hcc hep hreg (fun _ ↦ rfl) (fun _ ↦ rfl) (β := OrderHom.id) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun y _ ↦ ⟨y, rfl⟩) (fun _ _ b _ _ ↦ ⟨b, rfl⟩) PCellModel.crsCompat_pointModel

/-- **`CrsMsh c` is a mesh coarsening.** -/
theorem isCoarsening_CrsMshGen {n : ℕ} {T T' : Truss.Tower n (PartOrd.of PUnit.{1})}
    (c : T.Hom T' OrderHom.id) (hcc : c.IsCoarsening) (hep : c.IsEndPres)
    (hreg : T'.RegEndsMono) : (CrsMshGen c hcc hep hreg).IsCoarsening :=
  isCoarsening_CrsMshGenAux c hcc hep hreg _ _ _ _ _ _ _

/-- **`ETrs (CrsMsh c) = c`** (DD arXiv Constr 4.125), through the isomorphisms
`ETrs (CMsh T) ≅ T`. -/
theorem isNatSq_etrsCrsMshGen {n : ℕ} {T T' : Truss.Tower n (PartOrd.of PUnit.{1})}
    (c : T.Hom T' OrderHom.id) (hcc : c.IsCoarsening) (hep : c.IsEndPres)
    (hreg : T'.RegEndsMono) :
    Tower.Hom.IsNatSq (ETrsGen.map (hasEntrBundles_CMshGen T) (hasEntrBundles_CMshGen T')
      (CrsMshGen c hcc hep hreg)) (etrsCMshGenIso T) (etrsCMshGenIso T') c :=
  isNatSq_etrsCrsMshGenAux c hcc hep hreg _ _ _ _ _ _ _ _ _

end FCT.Mesh

/-! ### Checks -/

namespace FCT.Mesh.Tests

open FCT.Truss FCT.Truss.LSTower FCT.Mesh

lemma isOpen_str_five : (Coord.str 5 1).IsOpen := by
  unfold OneTrussStr.IsOpen
  decide

/-- The open 1-truss `r ≺ s ≺ r ≺ s ≺ r`, as a tower over the point. -/
def openFive : Truss.Tower 1 (PartOrd.of PUnit.{1}) :=
  Tower.ofBundle (B := PartOrd.of PUnit.{1}) (E := PartOrd.of (Coord 5 1))
    (pointBundle (Coord.str 5 1))

/-- The open 1-truss `r ≺ s ≺ r`, as a tower over the point. -/
def openThree : Truss.Tower 1 (PartOrd.of PUnit.{1}) :=
  Tower.ofBundle (B := PartOrd.of PUnit.{1}) (E := PartOrd.of (Coord 3 1))
    (pointBundle (Coord.str 3 1))

/-- The index map of `r s r s r → r s r`, collapsing the first `r s r` onto `r`. -/
def collapseIdxL (i : ℕ) : ℕ := if i ≤ 2 then 0 else i - 2

/-- `r s r s r → r s r`, collapsing the first `r s r` onto `r`. -/
def collapseLeft : OneTrussStr.Hom (Coord.str 5 1) (Coord.str 3 1) where
  toFun a := ⟨⟨collapseIdxL a.idx.val, by unfold collapseIdxL; split_ifs <;> omega⟩⟩
  face_mono := by
    intro a b
    revert a b
    decide
  frame_mono := by
    intro a b h
    change collapseIdxL a.idx.val ≤ collapseIdxL b.idx.val
    change a.idx.val ≤ b.idx.val at h
    unfold collapseIdxL
    split_ifs <;> omega

lemma collapseLeft_isCoarsening : collapseLeft.IsCoarsening :=
  ⟨by intro a; revert a; decide, by intro y; revert y; decide⟩

/-- The coarsening `openFive → openThree` given by `collapseLeft`. -/
def collapseLeftTower : openFive.Hom openThree OrderHom.id :=
  ⟨⟨⟨collapseLeft.toFun, collapseLeft.face_mono⟩, fun _ ↦ Subsingleton.elim _ _,
    fun _ _ _ h ↦ collapseLeft.frame_mono h⟩, PUnit.unit⟩

lemma isCoarsening_collapseLeftTower : collapseLeftTower.IsCoarsening := by
  refine ⟨fun x ↦ ⟨fun a ha ↦ collapseLeft_isCoarsening.1 a.1 ha, fun y ↦ ?_⟩, trivial⟩
  obtain ⟨a, ha⟩ := collapseLeft_isCoarsening.2 y.1
  exact ⟨⟨a, Subsingleton.elim _ _⟩, Subtype.ext ha⟩

/-- Coarsenings of open trusses are endpoint-preserving: there are no singular endpoints. -/
lemma isEndPres_collapseLeftTower : collapseLeftTower.IsEndPres := by
  refine ⟨fun x a ha ↦ ?_, trivial⟩
  have h : ((pointBundle (Coord.str 5 1)).fibre x).IsOpen :=
    (OneTrussStr.isOpen_ofOrderIso _).2 isOpen_str_five
  rw [OneTrussStr.singEnds_eq_empty_of_isOpen h] at ha
  exact ha.elim

/-- **The collapse `r s r s r → r s r` realizes to a mesh coarsening** `(0, 4) → (0, 2)` of open
intervals, whose entrance path truss map is the collapse. -/
example : (CrsMshGen collapseLeftTower isCoarsening_collapseLeftTower
    isEndPres_collapseLeftTower (Tower.regEndsMono_one _)).IsCoarsening :=
  isCoarsening_CrsMshGen _ _ _ _

example : Tower.Hom.IsNatSq (ETrsGen.map (hasEntrBundles_CMshGen _) (hasEntrBundles_CMshGen _)
    (CrsMshGen collapseLeftTower isCoarsening_collapseLeftTower isEndPres_collapseLeftTower
      (Tower.regEndsMono_one _))) (etrsCMshGenIso _) (etrsCMshGenIso _) collapseLeftTower :=
  isNatSq_etrsCrsMshGen _ _ _ _

end FCT.Mesh.Tests
