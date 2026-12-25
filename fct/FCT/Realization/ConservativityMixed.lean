module

public import FCT.Realization.BundleIsoWeak
public import FCT.Realization.CrsMshGen

/-!
# Conservativity and realized coarsenings for meshes with mixed ends, from `WeakInterp`

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Prop 4.83 (conservativity of
the entrance path truss functor) and Constr 4.125 (realizing coarsenings of truss towers by mesh
coarsenings of classifying meshes), **for any end types**, given the interpolation step over bases
that need not be open (`Interp.WeakInterp`, FCT/Realization/InterpWeak.lean).

The existing proofs (`exists_iso_CMshGenAux`, `CrsMshGenAux`) need the old cells of every completed
stage below the top to form a lower set, which is equivalent to monotone regular ends
(`Bundle.isLowerSet_range_stageIncl_iff`).  They use this in two places: the radial interpolation
of cut pairs, and the continuity of the inverse bundle isomorphism by local compactness.  Here the
second is replaced by properness of the projection (`MeshFamily.kappaWHomeo`,
FCT/Realization/BundleIsoWeak.lean), and the first is the hypothesis `WeakInterp`.  Nothing else
in the inductions uses the lower set condition.  `WeakInterp` is proved (`Interp.weakInterp`,
FCT/Realization/InterpTietze.lean); the unconditional consequences are in
FCT/Coarsening/ClassifyGap.lean.

* **`exists_iso_CMshGenAux_of_weakInterp`**: `exists_iso_CMshGenAux` with neither
  `U.RegEndsMono` nor the lower set condition.
* `MeshFamily.crsHomeoPW` … `crsStagePW_compat`: the one-stage coarsening over any partial base.
* **`CrsMshGenAuxW`**, `isCoarsening_CrsMshGenAuxW`, **`isNatSq_etrsCrsMshGenAuxW`**: `CrsMshGenAux`
  without monotone regular ends of the target.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Truss FCT.Truss.Bundle

namespace FCT.Mesh

universe u v w

/-! ### Conservativity -/

/-- **Conservativity onto classifying meshes, any end types, from `WeakInterp`** (DD arXiv Prop 4.83
without monotone regular ends): `exists_iso_CMshGenAux` without the condition on `U` and without the
lower set condition on the old cells, given the interpolation step `Interp.WeakInterp` over bases
that need not be open.  At each stage the bundle isomorphism is `MeshFamily.kappaPartWStrat`, whose
inverse is continuous by properness, not by local compactness. -/
theorem exists_iso_CMshGenAux_of_weakInterp (hW : Interp.WeakInterp.{0}) :
    {n : ℕ} → {X : Type u} → [TopologicalSpace X] → {I : Type v} →
    {τ : X → I} → [Fact (IsEntrAntisymm τ)] → (T : MeshTower n τ) → T.IsBundleTower →
    T.HasSingularLimits → (hΦ : T.HasEntrBundles) →
    {X' : Type u} → [TopologicalSpace X'] → {I' : Type v} → {τ' : X' → I'} →
    [Fact (IsEntrAntisymm τ')] → {B : PartOrd.{0}} → (U : Truss.Tower n B) →
    {C : Type} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) →
    (r : C →o B) → (hri : ∀ x, r (i x) = x) →
    (N : PCellModel τ' C (range i)) → (h : StratHomeo τ τ') →
    (J : Tower.Iso (ETrsGen T hΦ) U (h.fposIso.trans (baseIso hri N))) →
    (hΦ' : (CMshGenAux U i r hri N).HasEntrBundles) →
    ∃ (k : T.Hom (CMshGenAux U i r hri N) h.toStratMap)
      (k' : (CMshGenAux U i r hri N).Hom T h.symm.toStratMap),
      (k.comp k').Eqv (MeshTower.Hom.id T) ∧ (k'.comp k).Eqv (MeshTower.Hom.id _) ∧
      Tower.Hom.IsNatSq (ETrsGen.map hΦ hΦ' k) J (etrsCMshGenAuxIso U i r hri N)
        (Tower.Hom.id U) ∧
      Tower.Hom.IsNatSq (ETrsGen.map hΦ' hΦ k') (etrsCMshGenAuxIso U i r hri N) J
        (Tower.Hom.id U)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨PUnit.unit, PUnit.unit, trivial, trivial, trivial, trivial⟩
  | m + 1, _, _, _, _, _, ⟨F, T⟩, ⟨hB, hT⟩, ⟨hL, hLT⟩, ⟨hΦ, hΦT⟩, _, _, _, _, _, _, ⟨E, p, t⟩,
    _, _, _, _, i, r, hri, N, h, ⟨c, J⟩, ⟨_, hΦT'⟩ => by
    let _ := (p.stage r).fintypeTotal
    let _ : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    have hB' := isBundle_stageMesh p hri N
    have hL' := hasSingularLimits_stageMesh p hri N
    have hΦ' := (entrIso_stageMesh p hri N).isEntrBundle
    let r' := (entrIso_stageMesh p hri N).isoOver
    have hα : (h.fposIso.trans (baseIso hri N)).trans (baseIso hri N).symm = h.fposIso := by
      ext a; simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply]
    set c' := (c.trans r'.symm).cast hα
    have L := MeshFamily.LandData.of_isoOver_gen hΦ hΦ' h c' hL hL' hB'
    have hE := MeshFamily.IsoOver.endMatch hΦ hΦ' h c'
    let gc := MeshFamily.globalCuts_genStage (p.stage r) N (range (p.stageIncl r i hri))
      (fun c ↦ p.stage_fibre_isClosed c) (isOldPart_stage p hri)
    obtain ⟨G, hG⟩ := hW _ (MeshFamily.cutPairW (hB.compact hL).1.isClosedLim
      (hB'.compact hL').1.isClosedLim h (L.compactMixed hB hB' hE) N gc)
      (MeshFamily.cutPairW_gStrict _ _ _ _ _ _)
    set κ := MeshFamily.kappaPartWStrat hB hB' hL hL' h L hE N gc hG
    have hβ : c.toOrderIso =
        κ.fposIso.trans (baseIso (stageRetr_stageIncl p hri) (stageModel p r hri N)) := by
      rw [MeshFamily.kappaPartWStrat_fposIso hB hB' hL hL' h L hE N gc hG hΦ hΦ' c']
      refine DFunLike.ext _ _ fun a ↦ ?_
      change c.toOrderIso a = r'.toOrderIso (((c.trans r'.symm).cast hα).toOrderIso a)
      rw [IsoOver.cast_toOrderIso]
      exact (r'.toOrderIso.apply_symm_apply _).symm
    obtain ⟨k, k', hk, hk', nk, nk'⟩ := exists_iso_CMshGenAux_of_weakInterp hW T hT hLT hΦT t
      (p.stageIncl r i hri) (p.stageRetr r) (stageRetr_stageIncl p hri)
      (stageModel p r hri N) κ (J.cast hβ) hΦT'
    refine ⟨⟨MeshFamily.kappaPartWHom hB hB' hL hL' h L hE N gc hG, k⟩,
      ⟨MeshFamily.kappaPartWInvHom hB hB' hL hL' h L hE N gc hG, k'⟩,
      ⟨κ.toHomeomorph.symm_apply_apply, hk⟩, ⟨κ.toHomeomorph.apply_symm_apply, hk'⟩,
      ⟨fun e ↦ ?_, Tower.Hom.IsNatSq.of_cast_left hβ nk⟩,
      ⟨fun e ↦ ?_, Tower.Hom.IsNatSq.of_cast_right hβ nk'⟩⟩
    · change totIso p r hri N (κ.fposIso e) = c.toOrderIso e
      rw [hβ]; rfl
    · change c.toOrderIso (κ.fposIso.symm e) = totIso p r hri N e
      rw [hβ, OrderIso.trans_apply, OrderIso.apply_symm_apply]
      rfl


/-! ### The one-stage coarsening over any partial base -/

namespace MeshFamily

section CrsPW

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {X' : Type u} [TopologicalSpace X'] {S' : Type v} {τ' : X' → S'}
  {C D C' D' : Type w} [PartialOrder C] [PartialOrder D] [PartialOrder C'] [PartialOrder D']
  [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
  {q : Bundle C D} {q' : Bundle C' D'} {β : C →o C'} {c : q.HomOver q' β}
  (hcr : c.IsCoarsening) (hc : ∀ y, (q.fibre y).IsClosed) (hc' : ∀ y, (q'.fibre y).IsClosed)
  {A : Set C} {A' : Set C'} {M : PCellModel τ C A} {M' : PCellModel τ' C' A'}
  {f : CrsMap τ τ'} (hM : M.CrsCompat M' f β)



variable [Fintype D]

variable [Fintype D'] (hW : Interp.WeakInterp.{w})

include hcr hc hc' hM hW

omit [Fintype D] in
/-- An interpolation of the weak cut pair of the coarsened family and the closed realization of the
target bundle, from `WeakInterp`. -/
lemma crsInterp_exists :
    (cutPairW (isClosedLim_crsFamP hcr hc hc' hM) isClosedLim_fullStage f.pullHomeo
      (landData_crsFamP hcr hc hc' hM) M' globalCuts_fullStage).HasInterp :=
  hW C' _ (cutPairW_gStrict _ _ _ _ _ _)

/-- The chosen interpolation. -/
def crsInterp : OrdReal C' → ℝ → ℝ := (crsInterp_exists hcr hc hc' hM hW).choose

omit [Fintype D] in
lemma crsInterp_spec :
    (cutPairW (isClosedLim_crsFamP hcr hc hc' hM) isClosedLim_fullStage f.pullHomeo
      (landData_crsFamP hcr hc hc' hM) M' globalCuts_fullStage).IsInterp
      (crsInterp hcr hc hc' hM hW) :=
  (crsInterp_exists hcr hc hc' hM hW).choose_spec

/-- **The stage homeomorphism over a partial base**: the bundle isomorphism between the coarsened
family and the closed realization of the target bundle, over `f`. -/
def crsHomeoPW : (fullStage q hc M).total ≃ₜ (fullStage q' hc' M').total :=
  (Homeomorph.setCongr (total_crsFamP hcr hc hc' hM)).trans
    (kappaWHomeo (F := crsFamP q q' c hcr hc hc' M M' f hM) (isClosedLim_crsFamP hcr hc hc' hM)
      isClosedLim_fullStage f.pullHomeo (landData_crsFamP hcr hc hc' hM) M'
      globalCuts_fullStage (crsInterp_spec hcr hc hc' hM hW))

lemma crsHomeoPW_fst (z : (fullStage q hc M).total) :
    (crsHomeoPW hcr hc hc' hM hW z).1.1 = f.toHomeomorph z.1.1 := rfl

lemma crsHomeoPW_strictMono {z z' : (fullStage q hc M).total} (hb : z.1.1 = z'.1.1)
    (hlt : z.1.2 < z'.1.2) :
    (crsHomeoPW hcr hc hc' hM hW z).1.2 < (crsHomeoPW hcr hc hc' hM hW z').1.2 :=
  kappaW_strictMono (F := crsFamP q q' c hcr hc hc' M M' f hM) _ _ _ _ _ _
    (crsInterp_spec hcr hc hc' hM hW)
    (q := ⟨z.1, by rw [← total_crsFamP hcr hc hc' hM]; exact z.2⟩)
    (q' := ⟨z'.1, by rw [← total_crsFamP hcr hc hc' hM]; exact z'.2⟩) hb hlt

/-- **The stage homeomorphism carries the cell of `e` into the cell of `c e`.** -/
theorem leastVertex_crsHomeoPW (z : (fullStage q hc M).total) :
    OrdReal.leastVertex
        (genPt q' M' univ hc' (isOldPart_univ q' A') (crsHomeoPW hcr hc hc' hM hW z)) =
      c.toFun (OrdReal.leastVertex (genPt q M univ hc (isOldPart_univ q A) z)) := by
  set w := crsHomeoPW hcr hc hc' hM hW z
  have h1 := fullStage_height (q := q') (hc := hc') (M := M') w
  have h2 : (fullStage q' hc' M').height w.1.1 w.1.2 =
      (crsFamP q q' c hcr hc hc' M M' f hM).height z.1.1 z.1.2 :=
    height_kappaW (F := crsFamP q q' c hcr hc hc' M M' f hM) _ _ _ _ _ _
      (crsInterp_spec hcr hc hc' hM hW)
      ⟨z.1, by rw [← total_crsFamP hcr hc hc' hM]; exact z.2⟩
  rw [height_crsFamP hcr hc hc' hM z] at h2
  have h3 := fullStage_leastVertex (q := q') (hc := hc') (M := M') w
  have h4 := fullStage_leastVertex (q := q) (hc := hc) (M := M) z
  rw [show w.1.1 = f.toHomeomorph z.1.1 from rfl, hM.leastVertex_apply, h4,
    ← c.proj_toFun] at h3
  exact eq_of_fpos_eq h3.symm (by omega)

variable {O : Set D} {O' : Set D'} (hO : IsOldPart q A O) (hO' : IsOldPart q' A' O')
  (hold : ∀ e, q.proj e ∈ A → (c.toFun e ∈ O' ↔ e ∈ O))

include hO hO' hold in
/-- **The stage homeomorphism of the realizations restricted to old elements.** -/
def crsHomeoOldW : (genStage q M O hc hO).total ≃ₜ (genStage q' M' O' hc' hO').total :=
  homeoRestrict (total_subset_full hO) (total_subset_full hO') (crsHomeoPW hcr hc hc' hM hW)
    (fun z hz ↦ by
      rw [mem_old_iff hO', leastVertex_crsHomeoPW,
        hold _ (proj_mem_full hc ⟨z, total_subset_full hO hz⟩)]
      exact (mem_old_iff hO ⟨z, total_subset_full hO hz⟩).1 hz)
    (fun w hw ↦ by
      set z := (crsHomeoPW hcr hc hc' hM hW).symm ⟨w, total_subset_full hO' hw⟩
      rw [mem_old_iff hO, ← hold _ (proj_mem_full hc z), ← leastVertex_crsHomeoPW hcr hc hc' hM hW,
        Homeomorph.apply_symm_apply]
      exact (mem_old_iff hO' ⟨w, total_subset_full hO' hw⟩).1 hw)

include hO hO' hold in
lemma crsHomeoOldW_val (z : (genStage q M O hc hO).total) :
    (crsHomeoOldW hcr hc hc' hM hW hO hO' hold z).1 =
      (crsHomeoPW hcr hc hc' hM hW ⟨z.1, total_subset_full hO z.2⟩).1 := rfl

include hO hO' hold in
/-- The stage homeomorphism of the old parts carries the cell of `e` into the cell of `c e`. -/
theorem leastVertex_crsHomeoOldW (z : (genStage q M O hc hO).total) :
    OrdReal.leastVertex (genPt q' M' O' hc' hO' (crsHomeoOldW hcr hc hc' hM hW hO hO' hold z)) =
      c.toFun (OrdReal.leastVertex (genPt q M O hc hO z)) :=
  leastVertex_crsHomeoPW hcr hc hc' hM hW ⟨z.1, total_subset_full hO z.2⟩

include hO hO' hold in
/-- **The one-stage mesh coarsening over a partial base**: the stage homeomorphism of the old
parts, with the label map sending the sheet of `e` to the sheet of `c e`. -/
def crsStagePW : CrsMap (genStage q M O hc hO).tot (genStage q' M' O' hc' hO').tot where
  toHomeomorph := crsHomeoOldW hcr hc hc' hM hW hO hO' hold
  lab t := (genCellModel q M O hc hO).lift (fun e ↦ genLabel q' M' O' (c.toFun e)) (f.lab t.1, 0) t
  comm z := by
    rw [(genCellModel q M O hc hO).lift_label, (genCellModel q' M' O' hc' hO').label]
    change genLabel q' M' O' (OrdReal.leastVertex (genPt q' M' O' hc' hO' _)) = _
    rw [leastVertex_crsHomeoOldW]
    rfl

include hO hO' hold in
/-- The one-stage mesh coarsening over a partial base as a map of 1-mesh families over `f`. -/
def crsStagePHomW : Hom (genStage q M O hc hO) (genStage q' M' O' hc' hO') f.toStratMap where
  toStratMap := (crsStagePW hcr hc hc' hM hW hO hO' hold).toStratMap
  fst _ := rfl
  mono z z' hb hle := by
    rcases hle.lt_or_eq with hlt | heq
    · exact (crsHomeoPW_strictMono hcr hc hc' hM hW (z := ⟨z.1, total_subset_full hO z.2⟩)
        (z' := ⟨z'.1, total_subset_full hO z'.2⟩) hb hlt).le
    · have : z = z' := Subtype.ext (Prod.ext hb heq)
      rw [this]

include hO hO' hold in
/-- The one-stage mesh coarsening over a partial base is compatible with the partial cellular
models of the realizations, over `c`. -/
theorem crsStagePW_compat :
    (genCellModel q M O hc hO).CrsCompat (genCellModel q' M' O' hc' hO')
      (crsStagePW hcr hc hc' hM hW hO hO' hold) c.toFun where
  leastVertex_apply z := leastVertex_crsHomeoOldW hcr hc hc' hM hW hO hO' hold z
  lab_ι e he := (genCellModel q M O hc hO).lift_ι (fun e ↦ genLabel q' M' O' (c.toFun e))
    (f.lab ((genCellModel q M O hc hO).ι e).1, 0) he

end CrsPW

end MeshFamily

/-! ### Stages and towers -/

open MeshFamily

section StageW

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
  (hM : M.CrsCompat M' f β) (hW : Interp.WeakInterp.{w})

variable [Fintype (p.pullback r).CplTot] [Fintype (p'.pullback r').CplTot]

include hβi hnew hM hW in
/-- **The one-stage mesh coarsening of general stages** (DD arXiv Constr 4.125, one stage): the
homeomorphism of the closed realizations over the partial bases realizing the completed
coarsening, restricted to the old elements. -/
def stageCrsW : CrsMap (stageMesh p r hri M).tot (stageMesh p' r' hri' M').tot :=
  crsStagePW (c := c.crsStageMap (fun x ↦ (hc x).isEndSurj) hβr)
    (c.isCoarsening_crsStageMap hβr hc)
    (fun y ↦ p.stage_fibre_isClosed y) (fun y ↦ p'.stage_fibre_isClosed y) hM hW
    (isOldPart_stage p hri) (isOldPart_stage p' hri') (hold_crsStageMap hc hri hri' hβr hβi hnew)

include hβi hnew hM hW in
/-- The one-stage mesh coarsening of general stages as a map of 1-mesh families over `f`. -/
def stageCrsHomW : MeshFamily.Hom (stageMesh p r hri M) (stageMesh p' r' hri' M') f.toStratMap :=
  crsStagePHomW (c := c.crsStageMap (fun x ↦ (hc x).isEndSurj) hβr)
    (c.isCoarsening_crsStageMap hβr hc)
    (fun y ↦ p.stage_fibre_isClosed y) (fun y ↦ p'.stage_fibre_isClosed y) hM hW
    (isOldPart_stage p hri) (isOldPart_stage p' hri') (hold_crsStageMap hc hri hri' hβr hβi hnew)

lemma stageCrsHomW_toStratMap :
    (stageCrsHomW hc hri hri' hβr hβi hnew hM hW).toStratMap =
      (stageCrsW hc hri hri' hβr hβi hnew hM hW).toStratMap := rfl

/-- The one-stage mesh coarsening of general stages is compatible with the partial cellular
models of the realized stages, over the completed coarsening. -/
theorem stageCrsW_compat :
    (stageModel p r hri M).CrsCompat (stageModel p' r' hri' M')
      (stageCrsW hc hri hri' hβr hβi hnew hM hW)
      (c.crsStageMap (fun x ↦ (hc x).isEndSurj) hβr).toFun :=
  have h := crsStagePW_compat (c := c.crsStageMap (fun x ↦ (hc x).isEndSurj) hβr)
    (c.isCoarsening_crsStageMap hβr hc)
    (fun y ↦ p.stage_fibre_isClosed y) (fun y ↦ p'.stage_fibre_isClosed y) hM hW
    (isOldPart_stage p hri) (isOldPart_stage p' hri') (hold_crsStageMap hc hri hri' hβr hβi hnew)
  ⟨h.leastVertex_apply, fun a ha ↦ h.lab_ι a ⟨ha, range_stageIncl_subset p hri ha⟩⟩

end StageW

/-- **The mesh coarsening realizing a coarsening of general truss towers** (DD arXiv Constr 4.125)
over partial cellular models of completed bases compatible with the completed base map `β`: the
tower of one-stage mesh coarsenings of general stages, for any end types, from
`Interp.WeakInterp`: `CrsMshGenAux` without monotone regular ends of the target. -/
def CrsMshGenAuxW (hW : Interp.WeakInterp.{w}) :
    {n : ℕ} → {B B' : PartOrd.{w}} → {T : Truss.Tower n B} →
    {T' : Truss.Tower n B'} → {α : B →o B'} → (c : T.Hom T' α) → c.IsCoarsening →
    c.IsEndPres →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → {i : B →o C} →
    {r : C →o B} → (hri : ∀ x, r (i x) = x) →
    {C' : Type w} → [PartialOrder C'] → [Fintype C'] → [DecidableEq C'] → {i' : B' →o C'} →
    {r' : C' →o B'} → (hri' : ∀ x, r' (i' x) = x) →
    {β : C →o C'} → (∀ z, r' (β z) = α (r z)) → (∀ x, β (i x) = i' (α x)) →
    (∀ y, β y ∈ range i' → y ∈ range i) →
    {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    {M : PCellModel τ C (range i)} →
    {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} → {τ' : X' → S'} →
    {M' : PCellModel τ' C' (range i')} → {f : CrsMap τ τ'} → M.CrsCompat M' f β →
    (CMshGenAux T i r hri M).Hom (CMshGenAux T' i' r' hri' M') f.toStratMap
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, ⟨_, p, _⟩, ⟨_, p', _⟩, _, ⟨c, h⟩, ⟨hcr, hh⟩, ⟨hep, he⟩, _, _, _,
    _, _, r, hri, _, _, _, _, _, r', hri', _, hβr, hβi, hnew, _, _, _, _, _, _, _, _, _, _,
    _, hM =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    letI := (p'.stage r').fintypeTotal
    letI : DecidableEq (p'.pullback r').CplTot := Classical.decEq _
    have hc : ∀ x, (c.fib x).IsEPC := fun x ↦ ⟨hcr x, hep x⟩
    ⟨stageCrsHomW hc hri hri' hβr hβi hnew hM hW,
      CrsMshGenAuxW hW h hh he (stageRetr_stageIncl p hri) (stageRetr_stageIncl p' hri')
        (c.stageRetr_crsStageMap (fun x ↦ (hc x).isEndSurj) hβr)
        (c.crsStageMap_stageIncl (fun x ↦ (hc x).isEndSurj) hβr hri hri' hβi)
        (fun _ ↦ c.mem_range_of_crsStageMap (fun x ↦ (hc x).isEndSurj) hβr hri hri' hnew)
        (stageCrsW_compat hc hri hri' hβr hβi hnew hM hW)⟩

/-- **The realization is a mesh coarsening**: on every level its map of total spaces is a
homeomorphism. -/
theorem isCoarsening_CrsMshGenAuxW (hW : Interp.WeakInterp.{w}) :
    {n : ℕ} → {B B' : PartOrd.{w}} → {T : Truss.Tower n B} →
    {T' : Truss.Tower n B'} → {α : B →o B'} → (c : T.Hom T' α) → (hcc : c.IsCoarsening) →
    (hep : c.IsEndPres) →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → {i : B →o C} →
    {r : C →o B} → (hri : ∀ x, r (i x) = x) →
    {C' : Type w} → [PartialOrder C'] → [Fintype C'] → [DecidableEq C'] → {i' : B' →o C'} →
    {r' : C' →o B'} → (hri' : ∀ x, r' (i' x) = x) →
    {β : C →o C'} → (hβr : ∀ z, r' (β z) = α (r z)) → (hβi : ∀ x, β (i x) = i' (α x)) →
    (hnew : ∀ y, β y ∈ range i' → y ∈ range i) →
    {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    {M : PCellModel τ C (range i)} →
    {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} → {τ' : X' → S'} →
    {M' : PCellModel τ' C' (range i')} → {f : CrsMap τ τ'} → (hM : M.CrsCompat M' f β) →
    (CrsMshGenAuxW hW c hcc hep hri hri' hβr hβi hnew hM).IsCoarsening
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, p, _⟩, ⟨_, p', _⟩, _, ⟨c, h⟩, ⟨hcr, hh⟩, ⟨hep, he⟩, _, _, _,
    _, _, r, hri, _, _, _, _, _, r', hri', _, hβr, hβi, hnew, _, _, _, _, _, _, _, _, _, _,
    _, hM =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    letI := (p'.stage r').fintypeTotal
    letI : DecidableEq (p'.pullback r').CplTot := Classical.decEq _
    have hc : ∀ x, (c.fib x).IsEPC := fun x ↦ ⟨hcr x, hep x⟩
    ⟨⟨(stageCrsW hc hri hri' hβr hβi hnew hM hW).toHomeomorph, fun _ ↦ rfl⟩,
      isCoarsening_CrsMshGenAuxW hW h hh he (stageRetr_stageIncl p hri)
        (stageRetr_stageIncl p' hri') (c.stageRetr_crsStageMap (fun x ↦ (hc x).isEndSurj) hβr)
        (c.crsStageMap_stageIncl (fun x ↦ (hc x).isEndSurj) hβr hri hri' hβi)
        (fun _ ↦ c.mem_range_of_crsStageMap (fun x ↦ (hc x).isEndSurj) hβr hri hri' hnew)
        (stageCrsW_compat hc hri hri' hβr hβi hnew hM hW)⟩

/-- **The entrance path truss map of the realization is the coarsening** (DD arXiv Constr 4.125,
`ETrs (CrsMsh c) = c`): through the isomorphisms `ETrs (CMsh T) ≅ T`, over compatible partial
cellular models. -/
theorem isNatSq_etrsCrsMshGenAuxW (hW : Interp.WeakInterp.{w}) :
    {n : ℕ} → {B B' : PartOrd.{w}} → {T : Truss.Tower n B} →
    {T' : Truss.Tower n B'} → {α : B →o B'} → (c : T.Hom T' α) → (hcc : c.IsCoarsening) →
    (hep : c.IsEndPres) →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → {i : B →o C} →
    {r : C →o B} → (hri : ∀ x, r (i x) = x) →
    {C' : Type w} → [PartialOrder C'] → [Fintype C'] → [DecidableEq C'] → {i' : B' →o C'} →
    {r' : C' →o B'} → (hri' : ∀ x, r' (i' x) = x) →
    {β : C →o C'} → (hβr : ∀ z, r' (β z) = α (r z)) → (hβi : ∀ x, β (i x) = i' (α x)) →
    (hnew : ∀ y, β y ∈ range i' → y ∈ range i) →
    {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    {M : PCellModel τ C (range i)} →
    {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} → {τ' : X' → S'} →
    {M' : PCellModel τ' C' (range i')} → {f : CrsMap τ τ'} → (hM : M.CrsCompat M' f β) →
    [Fact (IsEntrAntisymm τ)] → [Fact (IsEntrAntisymm τ')] →
    (hΦ : (CMshGenAux T i r hri M).HasEntrBundles) →
    (hΦ' : (CMshGenAux T' i' r' hri' M').HasEntrBundles) →
    Tower.Hom.IsNatSq
      (ETrsGen.map hΦ hΦ' (CrsMshGenAuxW hW c hcc hep hri hri' hβr hβi hnew hM))
      (etrsCMshGenAuxIso T i r hri M) (etrsCMshGenAuxIso T' i' r' hri' M') c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | n + 1, _, _, ⟨E, p, _⟩, ⟨E', p', _⟩, _, ⟨c, h⟩, ⟨hcr, hh⟩, ⟨hep, he⟩, _, _, _,
    _, i, r, hri, _, _, _, _, i', r', hri', _, hβr, hβi, hnew, _, _, _, _, M, _, _, _, _, M',
    _, hM, _, _, ⟨_, hΦ⟩, ⟨_, hΦ'⟩ => by
    let _ := (p.stage r).fintypeTotal
    let _ : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    let _ := (p'.stage r').fintypeTotal
    let _ : DecidableEq (p'.pullback r').CplTot := Classical.decEq _
    have hc : ∀ x, (c.fib x).IsEPC := fun x ↦ ⟨hcr x, hep x⟩
    refine ⟨fun e ↦ ?_, isNatSq_etrsCrsMshGenAuxW hW h hh he (stageRetr_stageIncl p hri)
      (stageRetr_stageIncl p' hri') (c.stageRetr_crsStageMap (fun x ↦ (hc x).isEndSurj) hβr)
      (c.crsStageMap_stageIncl (fun x ↦ (hc x).isEndSurj) hβr hri hri' hβi)
      (fun _ ↦ c.mem_range_of_crsStageMap (fun x ↦ (hc x).isEndSurj) hβr hri hri' hnew)
      (stageCrsW_compat hc hri hri' hβr hβi hnew hM hW) hΦ hΦ'⟩
    set k := stageCrsHomW hc hri hri' hβr hβi hnew hM hW
    have hk := stageCrsW_compat hc hri hri' hβr hβi hnew hM hW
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


end FCT.Mesh
