module

public import FCT.Realization.ConservativityOpenTower

/-!
# Classifying meshes of general truss maps, and fullness of `ETrs` on open meshes

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): classifying meshes of general
truss bundle maps (our extension of Def 4.119), through the cubical compactification of maps (the
composite of the retraction, the map and the inclusion; compare Constrs 4.112–4.114), and the
`π₀`-part of weak faithfulness of the entrance path truss functor (§4.2.3), open case; with it the
open case of Thm 4.69 in its 1-categorical shadow (`MeshTrussEquivOpen`).

* `FCT.Truss.Bundle.stageRetr_fLE`: the retraction of a completed stage keeps the frame order;
  **`Bundle.HomOver.stageMap`**: the compactified map `stageIncl ∘ c ∘ stageRetr` of completed
  stages, frame-monotone in frame positions (`isFrameMono_stageMap`).
* `FCT.Mesh.PCellModel.Compat`, `PCellModel.pull`: partial cellular models compatible with a
  stratified map over a poset map, and lifting maps into the base of a partial cellular model.
* **`FCT.Mesh.MeshFamily.genStageHom`**: a map of completed stages carrying old elements to old
  elements realizes, through `|Δ D| → |Δ D'|`, to a map of the restricted realizations, compatible
  with the realized models (`compat_genStageHom`).
* **`FCT.Mesh.CMshGenAux.map`**: realizations of maps of general truss towers over compatible
  partial cellular models (regularity is not used), and naturality of `ETrs (CMsh T) ≅ T`
  (**`FCT.Mesh.isNatSq_etrsCMshGenAuxIso`**).
* **`FCT.Mesh.etrsFull_of_regEndsMono`**: fullness for meshes with singular limits whose
  entrance path trusses have monotone regular ends below the top (`Tower.RegEndsMono`), in
  particular for all `n`-meshes with singular limits, `n ≤ 2` (**`FCT.Mesh.etrsFull_of_le_two`**).
* **`FCT.Mesh.etrsFullOpen`**, **`FCT.Mesh.meshTrussEquivOpen`**.
-/

@[expose] public section

noncomputable section

open Set FCT.Geometry

/-! ### The compactified map of completed stages -/

namespace FCT.Truss.Bundle

open OneTrussStr OneTrussStr.Cpl

universe w

variable {B E C : Type w} [PartialOrder B] [PartialOrder E] [PartialOrder C] (p : Bundle B E)
  {r : C →o B}

/-- **The retraction of a completed stage keeps the frame order.** -/
lemma stageRetr_fLE {y : C} {s t : {z : (p.pullback r).CplTot // (p.stage r).proj z = y}}
    (h : ((p.stage r).fibre y).FLE s t) :
    (p.fibre (r y)).FLE ⟨p.stageRetr r s.1, by rw [proj_stageRetr, s.2]⟩
      ⟨p.stageRetr r t.1, by rw [proj_stageRetr, t.2]⟩ := by
  obtain ⟨s, rfl⟩ := s
  obtain ⟨⟨⟨y', d⟩, hd⟩, ht⟩ := t
  change y' = _ at ht
  subst ht
  have := (Cpl.retrHom (X := (p.pullback r).fibre ((p.stage r).proj s))).frame_mono
    (a := (p.pullback r).cplFibreIso _ ⟨s, rfl⟩) (b := (p.pullback r).cplFibreIso _ ⟨⟨(_, d), hd⟩, rfl⟩) h
  unfold OneTrussStr.FLE at this ⊢
  exact this

variable {p} {B' E' C' : Type w} [PartialOrder B'] [PartialOrder E'] [PartialOrder C']
  {p' : Bundle B' E'} {r' : C' →o B'} {i' : B' →o C'} (hri' : ∀ x, r' (i' x) = x) {α : B →o B'}

/-- **The compactified map of completed stages** (compare DD Constrs 4.112–4.114): the retraction,
the map, and the inclusion. -/
def HomOver.stageMap (c : p.HomOver p' α) (r : C →o B) :
    (p.pullback r).CplTot →o (p'.pullback r').CplTot :=
  (p'.stageIncl r' i' hri').comp (c.toFun.comp (p.stageRetr r))

lemma HomOver.stageMap_apply (c : p.HomOver p' α) (z : (p.pullback r).CplTot) :
    c.stageMap hri' r z = p'.stageIncl r' i' hri' (c.toFun (p.stageRetr r z)) := rfl

lemma HomOver.proj_stageMap (c : p.HomOver p' α) (z : (p.pullback r).CplTot) :
    (p'.stage r').proj (c.stageMap hri' r z) = i' (α (r ((p.stage r).proj z))) := by
  change i' (p'.proj (c.toFun (p.stageRetr r z))) = _
  rw [c.proj_toFun, proj_stageRetr]

/-- The compactified map is monotone in frame positions on fibres. -/
theorem HomOver.isFrameMono_stageMap (c : p.HomOver p' α) :
    IsFrameMono (p.stage r) ((p'.stage r').fh ∘ c.stageMap hri' r) := by
  intro y s t hst
  have h1 := stageRetr_fLE p hst
  have h2 := c.frame_mono (r y) h1
  have hfg : p'.proj (c.toFun (p.stageRetr r s.1)) = p'.proj (c.toFun (p.stageRetr r t.1)) := by
    rw [c.proj_toFun, c.proj_toFun, proj_stageRetr, proj_stageRetr, s.2, t.2]
  have h4 := (fpos_le_fpos_iff (p := p')).2 h2
  have h3 := (FCT.Mesh.stage_fpos_le_iff p' hri' hfg).2 h4
  simp only [Function.comp_apply, fh]
  exact Nat.cast_le.2 h3

end FCT.Truss.Bundle

/-! ### Partial cellular models compatible with maps -/

namespace FCT.Mesh

open FCT.Truss FCT.Truss.Bundle

universe u v w

/-- Partial cellular models **compatible** with a stratified map over a poset map: the map is the
realized poset map on the models, and carries the label of a cell to the label of its image. -/
structure PCellModel.Compat {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
    {X' : Type u} [TopologicalSpace X'] {S' : Type v} {τ' : X' → S'}
    {P P' : Type w} [PartialOrder P] [PartialOrder P'] [DecidableEq P'] {A : Set P} {A' : Set P'}
    (M : PCellModel τ P A) (M' : PCellModel τ' P' A') (f : StratMap τ τ') (α : P →o P') : Prop where
  φ_apply : ∀ x, M'.φ (f.toFun x) = OrdReal.map α (M.φ x)
  lab_ι : ∀ a ∈ A, f.lab (M.ι a) = M'.ι (α a)

namespace PCellModel

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S} {P : Type w} [PartialOrder P]
  {A : Set P} (N : PCellModel τ P A)

lemma Compat.mapsTo {X' : Type u} [TopologicalSpace X'] {S' : Type v} {τ' : X' → S'}
    {P' : Type w} [PartialOrder P'] [DecidableEq P'] {A' : Set P'} {M' : PCellModel τ' P' A'}
    {f : StratMap τ τ'} {α : P →o P'} (hM : N.Compat M' f α) {a : P} (ha : a ∈ A) : α a ∈ A' := by
  have := M'.leastVertex_mem (f.toFun (N.pt ha))
  rwa [hM.φ_apply, OrdReal.leastVertex_map, N.leastVertex_pt] at this

/-- A map into the base `cellsOf A`, lifted to the space. -/
def pull {Y : Type*} (g : Y → OrdReal P) (hg : ∀ y, g y ∈ cellsOf A) (y : Y) : X :=
  (N.exists_eq_of_cellsOf (hg y)).choose

lemma φ_pull {Y : Type*} (g : Y → OrdReal P) (hg : ∀ y, g y ∈ cellsOf A) (y : Y) :
    N.φ (N.pull g hg y) = g y :=
  (N.exists_eq_of_cellsOf (hg y)).choose_spec

lemma continuous_pull {Y : Type*} [TopologicalSpace Y] {g : Y → OrdReal P}
    (hg : ∀ y, g y ∈ cellsOf A) (hc : Continuous g) : Continuous (N.pull g hg) := by
  refine N.isEmbedding.isInducing.continuous_iff.2 ?_
  have : N.φ ∘ N.pull g hg = g := funext (N.φ_pull g hg)
  rw [this]; exact hc

end PCellModel

/-! ### The realization of a map of completed stages, restricted -/

namespace MeshFamily

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {X' : Type u} [TopologicalSpace X'] {S' : Type v} {τ' : X' → S'}
  {C D C' D' : Type w} [PartialOrder C] [PartialOrder D] [PartialOrder C'] [PartialOrder D']
  [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] [Fintype D] [DecidableEq D]
  [Fintype D'] [DecidableEq D']
  {q : Bundle C D} {A : Set C} {M : PCellModel τ C A} {O : Set D}
  {hc : ∀ y, (q.fibre y).IsClosed} {hO : IsOldPart q A O}
  {q' : Bundle C' D'} {A' : Set C'} {M' : PCellModel τ' C' A'} {O' : Set D'}
  {hc' : ∀ y, (q'.fibre y).IsClosed} {hO' : IsOldPart q' A' O'}
  {γ : C →o C'} {f : StratMap τ τ'}

omit [Fintype C] [Fintype C'] [Fintype D] [Fintype D'] [DecidableEq D] in
lemma map_proj_map_of {Fb : D →o D'} (hproj : ∀ e, q'.proj (Fb e) = γ (q.proj e))
    (w : OrdReal D) :
    OrdReal.map q'.proj (OrdReal.map Fb w) = OrdReal.map γ (OrdReal.map q.proj w) := by
  rw [← ContinuousMap.comp_apply, ← OrdReal.map_comp, ← ContinuousMap.comp_apply,
    ← OrdReal.map_comp]
  congr 2
  exact OrderHom.ext _ _ (funext hproj)

variable (Fb : D →o D') (hproj : ∀ e, q'.proj (Fb e) = γ (q.proj e))
  (hmono : IsFrameMono q (q'.fh ∘ Fb)) (hold : ∀ e ∈ O, Fb e ∈ O') (hM : M.Compat M' f γ)

omit [Fintype C'] [DecidableEq D] [Fintype D'] in
include hproj hold hM in
lemma map_genPt_mem (z : (genStage q M O hc hO).total) :
    OrdReal.map Fb (genPt q M O hc hO z) ∈ cellsOf (O' ∩ q'.proj ⁻¹' A') := by
  obtain ⟨-, h1, h2⟩ := genStage_tot z
  change OrdReal.leastVertex (OrdReal.map Fb (genPt q M O hc hO z)) ∈ O' ∩ q'.proj ⁻¹' A'
  rw [OrdReal.leastVertex_map]
  exact ⟨hold _ h1, by rw [mem_preimage, hproj]; exact PCellModel.Compat.mapsTo M hM h2⟩

variable (hc hO hc' hO') in
/-- **The realization of a map of completed stages, restricted to old elements** (our extension
of DD Def 4.119, one stage): the realized poset map `|Δ D| → |Δ D'|`, read through the partial
cellular models of the total spaces. -/
def genStageHom : MeshFamily.Hom (genStage q M O hc hO) (genStage q' M' O' hc' hO') f where
  toFun := (genCellModel q' M' O' hc' hO').pull _ (map_genPt_mem Fb hproj hold hM)
  continuous := PCellModel.continuous_pull _ _
    ((OrdReal.map Fb).continuous.comp (genCellModel q M O hc hO).isEmbedding.continuous)
  lab s := (genCellModel q M O hc hO).lift (fun e ↦ genLabel q' M' O' (Fb e)) (f.lab s.1, 0) s
  comm z := by
    rw [PCellModel.lift_label, (genStage_tot _).1]
    change genLabel q' M' O' (OrdReal.leastVertex ((genCellModel q' M' O' hc' hO').φ _)) = _
    rw [PCellModel.φ_pull, OrdReal.leastVertex_map]
    rfl
  fst z := by
    refine M'.isEmbedding.injective ?_
    rw [hM.φ_apply, φ_eq_map, φ_eq_map z]
    change OrdReal.map q'.proj ((genCellModel q' M' O' hc' hO').φ _) = _
    rw [PCellModel.φ_pull, map_proj_map_of hproj]
  mono z z' hzz hle := by
    rw [snd_eq_height, snd_eq_height (z := (genCellModel q' M' O' hc' hO').pull _ _ z')]
    change Bundle.height q'.fh ((genCellModel q' M' O' hc' hO').φ _) ≤
      Bundle.height q'.fh ((genCellModel q' M' O' hc' hO').φ _)
    rw [PCellModel.φ_pull, PCellModel.φ_pull, height_map, height_map]
    rw [snd_eq_height, snd_eq_height z'] at hle
    refine height_le_height_of_mono hmono ?_ hle
    rw [← φ_eq_map, ← φ_eq_map, hzz]

omit [DecidableEq D] in
/-- The realized map is compatible with the partial cellular models of the realizations. -/
theorem compat_genStageHom :
    (genCellModel q M O hc hO).Compat (genCellModel q' M' O' hc' hO')
      (genStageHom hc hO hc' hO' Fb hproj hmono hold hM).toStratMap Fb where
  φ_apply z := PCellModel.φ_pull (genCellModel q' M' O' hc' hO') _ (map_genPt_mem Fb hproj hold hM) z
  lab_ι e he := by
    change (genCellModel q M O hc hO).lift (fun e ↦ genLabel q' M' O' (Fb e)) _ _ = _
    exact PCellModel.lift_ι _ _ _ he

end MeshFamily

/-! ### Realizations of maps of general truss towers -/

section Stage

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {X' : Type u} [TopologicalSpace X'] {S' : Type v} {τ' : X' → S'}
  {B E C : Type w} [PartialOrder B] [PartialOrder E] [PartialOrder C] [Fintype C] [DecidableEq C]
  {B' E' C' : Type w} [PartialOrder B'] [PartialOrder E'] [PartialOrder C'] [Fintype C']
  [DecidableEq C']
  (p : Bundle B E) {r : C →o B} {i : B →o C} (hri : ∀ x, r (i x) = x)
  (M : PCellModel τ C (range i))
  (p' : Bundle B' E') {r' : C' →o B'} {i' : B' →o C'} (hri' : ∀ x, r' (i' x) = x)
  (M' : PCellModel τ' C' (range i'))
  [Fintype (p.pullback r).CplTot] [DecidableEq (p.pullback r).CplTot]
  [Fintype (p'.pullback r').CplTot] [DecidableEq (p'.pullback r').CplTot]
  {α : B →o B'} {γ : C →o C'} {f : StratMap τ τ'} (c : p.HomOver p' α)
  (hγ : ∀ x, γ x = i' (α (r x))) (hM : M.Compat M' f γ)

/-- **The realization of a map of general stages** (our extension of DD Def 4.119, one stage): the
realization of the compactified map of completed stages, restricted. -/
def stageHom : (stageMesh p r hri M).Hom (stageMesh p' r' hri' M') f :=
  MeshFamily.genStageHom (fun c ↦ p.stage_fibre_isClosed c) (isOldPart_stage p hri)
    (fun c ↦ p'.stage_fibre_isClosed c) (isOldPart_stage p' hri') (c.stageMap hri' r)
    (fun e ↦ by rw [c.proj_stageMap, hγ]) (c.isFrameMono_stageMap hri') (fun _ _ ↦ ⟨_, rfl⟩) hM

omit [DecidableEq (p.pullback r).CplTot] in
/-- The realized stage map is compatible with the partial cellular models of the total spaces. -/
theorem compat_stageHom :
    (stageModel p r hri M).Compat (stageModel p' r' hri' M')
      (stageHom p hri M p' hri' M' c hγ hM).toStratMap (c.stageMap hri' r) :=
  have h := MeshFamily.compat_genStageHom (hc := fun c ↦ p.stage_fibre_isClosed c)
    (hO := isOldPart_stage p hri) (hc' := fun c ↦ p'.stage_fibre_isClosed c)
    (hO' := isOldPart_stage p' hri') (c.stageMap hri' r)
    (fun e ↦ by rw [c.proj_stageMap, hγ]) (c.isFrameMono_stageMap hri') (fun _ _ ↦ ⟨_, rfl⟩) hM
  ⟨h.φ_apply, fun a ha ↦ h.lab_ι a ⟨ha, range_stageIncl_subset p hri ha⟩⟩

end Stage

/-- **The classifying mesh of a map of general truss towers** (our extension of DD Def 4.119) over
compatible partial cellular models of the bases: the tower of realized stage maps. -/
def CMshGenAux.map : {n : ℕ} → {B B' : PartOrd.{w}} → {T : Truss.Tower n B} →
    {T' : Truss.Tower n B'} → {α : B →o B'} → T.Hom T' α →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) →
    (r : C →o B) → (hri : ∀ x, r (i x) = x) →
    {C' : Type w} → [PartialOrder C'] → [Fintype C'] → [DecidableEq C'] → (i' : B' →o C') →
    (r' : C' →o B') → (hri' : ∀ x, r' (i' x) = x) →
    {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    {M : PCellModel τ C (range i)} →
    {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} → {τ' : X' → S'} →
    {M' : PCellModel τ' C' (range i')} → {f : StratMap τ τ'} → {γ : C →o C'} →
    (∀ x, γ x = i' (α (r x))) → M.Compat M' f γ →
    (CMshGenAux T i r hri M).Hom (CMshGenAux T' i' r' hri' M') f
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _ => PUnit.unit
  | _ + 1, _, _, ⟨_, p, _⟩, ⟨_, p', _⟩, _, ⟨c, h⟩, _, _, _, _, i, r, hri, _, _, _, _, i', r',
    hri', _, _, _, _, M, _, _, _, _, M', _, _, hγ, hM =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    letI := (p'.stage r').fintypeTotal
    letI : DecidableEq (p'.pullback r').CplTot := Classical.decEq _
    ⟨stageHom p hri M p' hri' M' c hγ hM,
      CMshGenAux.map h (p.stageIncl r i hri) (p.stageRetr r) (stageRetr_stageIncl p hri)
        (p'.stageIncl r' i' hri') (p'.stageRetr r') (stageRetr_stageIncl p' hri') (fun _ ↦ rfl)
        (compat_stageHom p hri M p' hri' M' c hγ hM)⟩

/-- **`ETrs (CMsh T) ≅ T` is natural** for maps of general truss towers (DD Obs 4.121) over
compatible partial cellular models: the entrance path truss map of the realization of `c` is `c`,
through the isomorphisms. -/
theorem isNatSq_etrsCMshGenAuxIso : {n : ℕ} → {B B' : PartOrd.{w}} → {T : Truss.Tower n B} →
    {T' : Truss.Tower n B'} → {α : B →o B'} → (c : T.Hom T' α) →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) →
    (r : C →o B) → (hri : ∀ x, r (i x) = x) →
    {C' : Type w} → [PartialOrder C'] → [Fintype C'] → [DecidableEq C'] → (i' : B' →o C') →
    (r' : C' →o B') → (hri' : ∀ x, r' (i' x) = x) →
    {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    {M : PCellModel τ C (range i)} →
    {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} → {τ' : X' → S'} →
    {M' : PCellModel τ' C' (range i')} → {f : StratMap τ τ'} → {γ : C →o C'} →
    (hγ : ∀ x, γ x = i' (α (r x))) → (hM : M.Compat M' f γ) →
    [Fact (IsEntrAntisymm τ)] → [Fact (IsEntrAntisymm τ')] →
    (hΦ : (CMshGenAux T i r hri M).HasEntrBundles) → (hΦ' : (CMshGenAux T' i' r' hri' M').HasEntrBundles) →
    Tower.Hom.IsNatSq (ETrsGen.map hΦ hΦ' (CMshGenAux.map c i r hri i' r' hri' hγ hM))
      (etrsCMshGenAuxIso T i r hri M) (etrsCMshGenAuxIso T' i' r' hri' M') c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨E, p, t⟩, ⟨E', p', t'⟩, _, ⟨c, h⟩, _, _, _, _, i, r, hri, _, _, _, _, i', r',
    hri', _, _, _, _, M, _, _, _, _, M', _, _, hγ, hM, _, _, ⟨_, hΦ⟩, ⟨_, hΦ'⟩ => by
    let _ := (p.stage r).fintypeTotal
    let _ : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    let _ := (p'.stage r').fintypeTotal
    let _ : DecidableEq (p'.pullback r').CplTot := Classical.decEq _
    refine ⟨fun e ↦ ?_, isNatSq_etrsCMshGenAuxIso h (p.stageIncl r i hri) (p.stageRetr r)
      (stageRetr_stageIncl p hri) (p'.stageIncl r' i' hri') (p'.stageRetr r')
      (stageRetr_stageIncl p' hri') (fun _ ↦ rfl) (compat_stageHom p hri M p' hri' M' c hγ hM)
      hΦ hΦ'⟩
    set k := stageHom p hri M p' hri' M' c hγ hM
    have hk := compat_stageHom p hri M p' hri' M' c hγ hM
    change p'.stageRetr r' ((stageModel p' r' hri' M').cell (k.toStratMap.fpos e)) =
      c.toFun (p.stageRetr r ((stageModel p r hri M).cell e))
    have hcell : ((stageModel p' r' hri' M').cell (k.toStratMap.fpos e) : _) =
        c.stageMap hri' r ((stageModel p r hri M).cell e) := by
      refine (stageModel p' r' hri' M').cell_eq ⟨_, rfl⟩ ?_
      change _ = k.lab e.1
      conv_rhs => rw [← (stageModel p r hri M).ι_cell e]
      exact (hk.lab_ι _ ((stageModel p r hri M).cell e).2).symm
    rw [hcell]
    rfl

/-! ### Fullness, and the open equivalence -/

/-- The model of the point by its entrance path poset is compatible with the identity. -/
lemma PCellModel.compat_fposPointModel :
    fposPointModel.{0, 0}.toPCell.Compat fposPointModel.{0, 0}.toPCell (StratMap.id pointStrat)
      OrderHom.id where
  φ_apply x := by rw [FCT.Geometry.OrdReal.map_id]; rfl
  lab_ι _ _ := rfl

/-- **Fullness of `ETrs` for `n`-meshes with monotone regular ends**: every map of the entrance path
trusses of `n`-meshes with singular limits, both with monotone regular ends below the top, is the
entrance path truss map of a map of meshes, namely the classifying mesh of the truss map between the
classifying meshes, conjugated by the isomorphisms of conservativity. Regularity of the
truss map is not used. -/
theorem etrsFull_of_regEndsMono {n : ℕ} (M M' : NMesh n) (hM : M.IsBundleTower)
    (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono)
    (hU' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id) :
    ∃ h : M.Hom M' (StratMap.id pointStrat), ETrsGen.map _ _ h = c := by
  let hΦ := MeshTower.hasEntrBundles_of_isBundleTower M hM hL
  let hΦ' := MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL'
  let U := ETrsGen M hΦ
  let U' := ETrsGen M' hΦ'
  let N := fposPointModel.{0, 0}.toPCell
  obtain ⟨a, -, -, -, na, -⟩ := exists_iso_CMshGenAux M hM hL hΦ U hU OrderHom.id OrderHom.id
    (fun _ ↦ rfl) (fun _ ↦ isLowerSet_range_id) N (StratHomeo.refl pointStrat)
    ((Tower.Iso.refl U).cast (DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _))
    (hasEntrBundles_CMshGenAux U _ _ _ N)
  obtain ⟨-, b', -, -, -, nb'⟩ := exists_iso_CMshGenAux M' hM' hL' hΦ' U' hU' OrderHom.id
    OrderHom.id (fun _ ↦ rfl) (fun _ ↦ isLowerSet_range_id) N (StratHomeo.refl pointStrat)
    ((Tower.Iso.refl U').cast (DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _))
    (hasEntrBundles_CMshGenAux U' _ _ _ N)
  let g := CMshGenAux.map c OrderHom.id OrderHom.id (fun _ ↦ rfl) OrderHom.id OrderHom.id
    (fun _ ↦ rfl) (M := N) (M' := N) (fun _ ↦ rfl) PCellModel.compat_fposPointModel
  refine ⟨a.comp (g.comp b'), ?_⟩
  have hnat := na.comp ((isNatSq_etrsCMshGenAuxIso c _ _ _ _ _ _ (fun _ ↦ rfl)
    PCellModel.compat_fposPointModel (hasEntrBundles_CMshGenAux U _ _ _ N)
    (hasEntrBundles_CMshGenAux U' _ _ _ N)).comp nb')
  have hE := Tower.Hom.IsNatSq.eqv_of_refl
    (Tower.Hom.IsNatSq.of_cast_right _ (Tower.Hom.IsNatSq.of_cast_left _ hnat))
  rw [Tower.Hom.id_comp, Tower.Hom.comp_id] at hE
  have e₁ : ETrsGen.map hΦ hΦ' (a.comp (g.comp b')) =
      (ETrsGen.map hΦ (hasEntrBundles_CMshGenAux U _ _ _ N) a).comp
        ((ETrsGen.map _ (hasEntrBundles_CMshGenAux U' _ _ _ N) g).comp (ETrsGen.map _ hΦ' b')) := by
    exact (ETrsGen.map_comp hΦ (hasEntrBundles_CMshGenAux U _ _ _ N) hΦ' a (g.comp b')).trans
      (congrArg _ (ETrsGen.map_comp _ (hasEntrBundles_CMshGenAux U' _ _ _ N) hΦ' g b'))
  rw [← e₁] at hE
  exact Tower.Hom.eq_of_eqv _ _ hE

/-- **Fullness of `ETrs` for `n`-meshes, `n ≤ 2`**, of any end types with singular limits. -/
theorem etrsFull_of_le_two {n : ℕ} (hn : n ≤ 2) (M M' : NMesh n) (hM : M.IsBundleTower)
    (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id) :
    ∃ h : M.Hom M' (StratMap.id pointStrat), ETrsGen.map _ _ h = c :=
  etrsFull_of_regEndsMono M M' hM hM' hL hL' (Tower.regEndsMono_of_le_two _ hn)
    (Tower.regEndsMono_of_le_two _ hn) c

/-- **Fullness of `ETrs` for open `n`-meshes** (the `π₀`-part of weak faithfulness, open case
over the point): every map of the entrance path trusses of open `n`-meshes with singular limits is
the entrance path truss map of a map of meshes (`etrsFull_of_regEndsMono`). Regularity of the truss
map is not used. -/
theorem etrsFullOpen (n : ℕ) : ETrsFullOpen n := by
  intro M M' hM hM' hL hL' c _
  exact etrsFull_of_regEndsMono M M' (MeshTower.isBundleTower_of_isOpenTower hM)
    (MeshTower.isBundleTower_of_isOpenTower hM') hL hL'
    (Tower.regEndsMono_of_isOpen _ (isOpen_ETrsGen M hM _))
    (Tower.regEndsMono_of_isOpen _ (isOpen_ETrsGen M' hM' _)) c

/-- **The weak equivalence of meshes and trusses, open case** (DD Thm 4.69), in its
`1`-categorical shadow: `ETrs` on open `n`-meshes with singular limits is essentially surjective,
conservative, and full on regular maps. -/
theorem meshTrussEquivOpen (n : ℕ) : MeshTrussEquivOpen n :=
  ⟨etrsEssSurjOpen n, etrsConservOpen n, etrsFullOpen n⟩

end FCT.Mesh
