module

public import FCT.Realization.HomCrsDegFull

/-!
# Realizations of truss degeneracies that are surjective on fibres

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Prop 4.82 and Rmk 4.101 for
degeneracies: a degeneracy of general truss towers is realized by a map of classifying meshes that
is surjective on fibres, so that its entrance path truss map is the degeneracy.

The realization of truss maps `CMshGenAux.map` (FCT/Realization/MapGen.lean) factors through the
retraction of the completed stages, so out of open fibres it is not surjective on fibres. Here a
truss degeneracy is first completed, sending new ends to new ends (`Bundle.HomOver.crsStageMap`,
which only needs a fibrewise surjection keeping end types), and the completed map is realized.

* `Bundle.HomOver.isFrameMono_fh`, `Bundle.HomOver.toFun_bot`, `Bundle.HomOver.toFun_top`: a map
  of bundles over a base map is frame-monotone in frame positions, and a fibrewise surjective one
  carries frame ends to frame ends.
* **`MeshFamily.genStageHom_fibSurj_full`**: the realization of a map of closed bundles over a
  base map carrying frame ends to frame ends is surjective on fibres, between the closed
  realizations (heights of frame ends, and the intermediate value theorem).
* **`MeshFamily.genStageHom_fibSurj`**: the same between the realizations restricted to old
  elements, when no new element goes to an old one.
* `stageDegHom`, `compat_stageDegHom`, **`stageDegHom_fibSurj`**: one stage, through the
  completion of a fibrewise surjection keeping end types.
* **`DegMshGenAux`**, **`isFibSurj_DegMshGenAux`**, **`isNatSq_etrsDegMshGenAux`**: the tower of
  realized completed stage maps of a truss degeneracy is surjective on fibres on every level, and
  its entrance path truss map is the degeneracy.
* `MeshFamily.fibStr_lOpen_iff`, `MeshFamily.fibStr_rOpen_iff`,
  `MeshFamily.Hom.sameEnds_of_entrMap`: the entrance path fibre over a stratum has a regular end
  exactly when the mesh fibres have an open end there, so a map keeps endpoint types when its
  entrance path truss map does.
* `MeshTower.Hom.IsFibSurj.comp`, `MeshTower.Hom.isFibSurj_of_inv`,
  **`MeshTower.Hom.isDegeneracy_of_etrs`**: a map surjective on fibres over a truss degeneracy is a
  mesh degeneracy.
* **`NMesh.exists_fibSurj_etrs_of_regEndsMono`** and
  **`NMesh.exists_isDegeneracy_etrs_of_regEndsMono`**: for `n`-meshes with singular limits whose entrance path trusses have monotone regular ends below
  the top (open, closed or mixed), every degeneracy of the entrance path trusses is the entrance
  path truss map of a mesh degeneracy. In particular for open `n`-meshes
  (**`NMesh.exists_isDegeneracy_etrs_open`**) and for all `n`-meshes with singular limits, `n ≤ 2`
  (**`NMesh.exists_isDegeneracy_etrs_of_le_two`**).
* Open degeneracies, packaged as for closed ones: **`NMesh.contractibleSpace_degMshFib_open_full`**
  (nonempty and contractible fibres), **`NMesh.etrsDegMshMapOpen_homotopyEquiv`**,
  **`NMesh.zerothHomotopyDegOpenEquiv`**, **`NMesh.subsingleton_homotopyGroup_deg_open`**, bundled
  as **`meshDegWeakEquivOpen`**.
* Mixed degeneracies, with monotone regular ends and **locally compact stage totals of the source**
  (`MeshTower.HasLCTotals`, the hypothesis of the lift method in the mixed case):
  **`NMesh.contractibleSpace_degMshFib_mixed_full`**, **`NMesh.etrsDegMshMapMixed_homotopyEquiv`**,
  **`NMesh.zerothHomotopyDegMixedEquiv`**, **`NMesh.subsingleton_homotopyGroup_deg_mixed`**, bundled
  as **`meshDegWeakEquivMixed`**. Local constancy of `ETrs` on mesh degeneracies holds for all
  sources with entrance path trusses. FCT/Realization/LCTotals.lean removes the local compactness
  hypothesis when every stage of the source has monotone open ends, in particular for 1-meshes.
-/

@[expose] public section

noncomputable section

open Set FCT.Geometry

/-! ### Maps of bundles over base maps -/

namespace FCT.Truss.Bundle

universe w

variable {C D C' D' : Type w} [PartialOrder C] [PartialOrder D] [PartialOrder C']
  [PartialOrder D'] {q : Bundle C D} {q' : Bundle C' D'} {γ : C →o C'}

/-- A map of bundles over a base map is frame-monotone in frame positions. -/
lemma HomOver.isFrameMono_fh (F : q.HomOver q' γ) : IsFrameMono q (q'.fh ∘ F.toFun) := by
  intro y s t hst
  have h := (fpos_le_fpos_iff (p := q')).2 (F.frame_mono y hst)
  exact Nat.cast_le.2 h

/-- A fibrewise surjective map of bundles carries frame-first elements to frame-first elements. -/
lemma HomOver.toFun_bot (F : q.HomOver q' γ) (hs : ∀ y, Function.Surjective (F.fib y).toFun)
    (y : C) : F.toFun ((q.fibre y).fmin).1 = ((q'.fibre (γ y)).fmin).1 :=
  congrArg Subtype.val (OneTrussStr.Hom.map_fmin (hs y))

/-- A fibrewise surjective map of bundles carries frame-last elements to frame-last elements. -/
lemma HomOver.toFun_top (F : q.HomOver q' γ) (hs : ∀ y, Function.Surjective (F.fib y).toFun)
    (y : C) : F.toFun ((q.fibre y).fmax).1 = ((q'.fibre (γ y)).fmax).1 :=
  congrArg Subtype.val (OneTrussStr.Hom.map_fmax (hs y))

end FCT.Truss.Bundle

namespace FCT.Mesh

open FCT.Truss FCT.Truss.Bundle

universe u v w

namespace MeshFamily

/-! ### Surjectivity on fibres of realized maps of completed stages -/

section FibSurj

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {X' : Type u} [TopologicalSpace X'] {S' : Type v} {τ' : X' → S'}
  {C D C' D' : Type w} [PartialOrder C] [PartialOrder D] [PartialOrder C'] [PartialOrder D']
  [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] [Fintype D] [DecidableEq D]
  [Fintype D'] [DecidableEq D']
  {q : Bundle C D} {A : Set C} {M : PCellModel τ C A}
  {hc : ∀ y, (q.fibre y).IsClosed}
  {q' : Bundle C' D'} {A' : Set C'} {M' : PCellModel τ' C' A'}
  {hc' : ∀ y, (q'.fibre y).IsClosed}
  {γ : C →o C'} {f : StratMap τ τ'}
  (Fb : D →o D') (hproj : ∀ e, q'.proj (Fb e) = γ (q.proj e))
  (hmono : IsFrameMono q (q'.fh ∘ Fb)) (hM : M.Compat M' f γ)

omit [DecidableEq D] in
/-- The realized map, read in `|Δ D'|`. -/
lemma genPt_genStageHom {O : Set D} {hO : IsOldPart q A O} {O' : Set D'}
    {hO' : IsOldPart q' A' O'} (hold : ∀ e ∈ O, Fb e ∈ O') (z : (genStage q M O hc hO).total) :
    genPt q' M' O' hc' hO' ((genStageHom hc hO hc' hO' Fb hproj hmono hold hM).toFun z) =
      OrdReal.map Fb (genPt q M O hc hO z) :=
  PCellModel.φ_pull (genCellModel q' M' O' hc' hO') _ _ z

omit [DecidableEq D] in
/-- The image height of a point of `|Δ D|` is its height against the composite. -/
lemma height_genStageHom {O : Set D} {hO : IsOldPart q A O} {O' : Set D'}
    {hO' : IsOldPart q' A' O'} (hold : ∀ e ∈ O, Fb e ∈ O') (z : (genStage q M O hc hO).total) :
    ((genStageHom hc hO hc' hO' Fb hproj hmono hold hM).toFun z).1.2 =
      Bundle.height (q'.fh ∘ Fb) (genPt q M O hc hO z) := by
  rw [snd_eq_height, genPt_genStageHom, height_map]

variable (hbot : ∀ y, Fb ((q.fibre y).fmin).1 = ((q'.fibre (γ y)).fmin).1)
  (htop : ∀ y, Fb ((q.fibre y).fmax).1 = ((q'.fibre (γ y)).fmax).1)

omit [DecidableEq D] in
include hbot htop in
/-- **The realization of a map of closed bundles carrying frame ends to frame ends is surjective
on fibres**, between the closed realizations over partial bases: the points at height `0` and at
the top height go to the points at height `0` and at the top height, and fibres are intervals. -/
theorem genStageHom_fibSurj_full :
    (genStageHom hc (isOldPart_univ q A) hc' (isOldPart_univ q' A') Fb hproj hmono
      (fun _ _ ↦ trivial) hM).FibSurj := by
  have hle (b : X) : (0 : ℝ) ≤ q.topHeight q.fh (M.φ b) :=
    (fullStage q hc M).lo_le_hi b
  refine Hom.fibSurj_of_ends _ (fun b ↦ ?_) (fun b ↦ ?_)
  · have hmem : (0 : ℝ) ∈ (fullStage q hc M).supp b := by
      rw [mem_supp_genStage]
      exact ⟨.inr ⟨trivial, rfl⟩, (hle b).lt_or_eq.imp id fun h ↦ ⟨trivial, h⟩⟩
    refine ⟨⟨(b, 0), hmem⟩, rfl, ?_⟩
    refine (height_genStageHom Fb hproj hmono hM _ _).trans ?_
    change _ = (0 : ℝ)
    set w := genPt q M univ hc (isOldPart_univ q A) ⟨(b, 0), hmem⟩
    have h0 : Bundle.height q.fh w = 0 := (snd_eq_height (z := ⟨(b, 0), hmem⟩)).symm
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun e he ↦
      mul_nonneg (coords_pos he).le (Nat.cast_nonneg (q.fpos e))).1 h0
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hfe : q.fpos e = 0 := by
      have := hterm e he
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (coords_pos he).ne'
      · exact_mod_cast h
    have hb : e = ((q.fibre (q.proj e)).fmin).1 :=
      eq_of_fpos_eq ((q.fibre _).fmin).2.symm (by rw [fpos_fmin]; exact hfe)
    change coords w e * (q'.fpos (Fb e) : ℝ) = 0
    rw [hb, hbot, fpos_fmin, Nat.cast_zero, mul_zero]
  · have hmem : q.topHeight q.fh (M.φ b) ∈ (fullStage q hc M).supp b := by
      rw [mem_supp_genStage]
      exact ⟨(hle b).lt_or_eq.imp (fun h ↦ h) fun h ↦ ⟨trivial, h.symm⟩, .inr ⟨trivial, rfl⟩⟩
    refine ⟨⟨(b, _), hmem⟩, rfl, ?_⟩
    set z : (fullStage q hc M).total := ⟨(b, _), hmem⟩
    set w := genPt q M univ hc (isOldPart_univ q A) z
    refine (height_genStageHom Fb hproj hmono hM _ _).trans ?_
    change _ = q'.topHeight q'.fh (M'.φ (f.toFun b))
    have hb : M.φ b = OrdReal.map q.proj w := φ_eq_map z
    have ht : Bundle.height q.fh w = q.topHeight q.fh (OrdReal.map q.proj w) := by
      rw [← hb]; exact (snd_eq_height z).symm
    rw [hM.φ_apply, hb, ← map_proj_map_of hproj, topHeight_map]
    change _ = Bundle.height (fun e' ↦ q'.fh ((q'.fibre (q'.proj e')).fmax).1) (OrdReal.map Fb w)
    rw [height_map]
    rw [Bundle.height, topHeight_map] at ht
    have hterm := (Finset.sum_eq_sum_iff_of_le fun e he ↦
      mul_le_mul_of_nonneg_left (by
        change (q.fpos e : ℝ) ≤ q.fpos ((q.fibre (q.proj e)).fmax).1
        rw [fpos_fmax]
        have := fpos_lt (p := q) e
        exact_mod_cast (by omega)) (coords_pos he).le).1 ht
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hfe : q.fpos e = q.fpos ((q.fibre (q.proj e)).fmax).1 := by
      have : (q.fpos e : ℝ) = q.fpos ((q.fibre (q.proj e)).fmax).1 :=
        mul_left_cancel₀ (coords_pos he).ne' (hterm e he)
      exact_mod_cast this
    have he' : e = ((q.fibre (q.proj e)).fmax).1 := eq_of_fpos_eq ((q.fibre _).fmax).2.symm hfe
    change coords w e * q'.fh (Fb e) = coords w e * q'.fh ((q'.fibre (q'.proj (Fb e))).fmax).1
    rw [hproj, ← htop, ← he']

variable {O : Set D} {O' : Set D'} (hO : IsOldPart q A O) (hO' : IsOldPart q' A' O')
  (hold : ∀ e ∈ O, Fb e ∈ O')

omit [DecidableEq D] in
/-- The realized map between the realizations restricted to old elements is the restriction of the
realized map between the closed realizations. -/
lemma genStageHom_val (z : (genStage q M O hc hO).total) :
    ((genStageHom hc hO hc' hO' Fb hproj hmono hold hM).toFun z).1 =
      ((genStageHom hc (isOldPart_univ q A) hc' (isOldPart_univ q' A') Fb hproj hmono
        (fun _ _ ↦ trivial) hM).toFun ⟨z.1, total_subset_full hO z.2⟩).1 := by
  set k := genStageHom hc hO hc' hO' Fb hproj hmono hold hM
  set k₀ := genStageHom hc (isOldPart_univ q A) hc' (isOldPart_univ q' A') Fb hproj hmono
    (fun _ _ ↦ trivial) hM
  have hinj := (genCellModel q' M' univ hc' (isOldPart_univ q' A')).isEmbedding.injective
  have : (⟨(k.toFun z).1, total_subset_full hO' (k.toFun z).2⟩ : (fullStage q' hc' M').total) =
      k₀.toFun ⟨z.1, total_subset_full hO z.2⟩ := by
    refine hinj ?_
    change genPt q' M' O' hc' hO' (k.toFun z) = genPt q' M' univ hc' _ (k₀.toFun _)
    rw [genPt_genStageHom]
    exact (genPt_genStageHom Fb hproj hmono hM (fun _ _ ↦ trivial) _).symm
  exact congrArg Subtype.val this

omit [DecidableEq D] in
include hbot htop in
/-- **The realization of a map of closed bundles carrying frame ends to frame ends and no new
element to an old one is surjective on fibres**, between the realizations restricted to old
elements: a preimage in the closed realization of an old point is old. -/
theorem genStageHom_fibSurj (hnew : ∀ e, q.proj e ∈ A → Fb e ∈ O' → e ∈ O) :
    (genStageHom hc hO hc' hO' Fb hproj hmono hold hM).FibSurj := by
  intro b y hy
  obtain ⟨p, hp, hpy⟩ := genStageHom_fibSurj_full Fb hproj hmono hM hbot htop b
    ⟨y.1, total_subset_full hO' y.2⟩ hy
  have hpO : p.1 ∈ (genStage q M O hc hO).total := by
    rw [mem_old_iff hO]
    refine hnew _ (genStage_tot p).2.2 ?_
    have h2 : OrdReal.leastVertex (genPt q' M' O' hc' hO' y) ∈ O' := (genStage_tot y).2.1
    change OrdReal.leastVertex (genPt q' M' univ hc' _ ⟨y.1, total_subset_full hO' y.2⟩) ∈ O'
      at h2
    have h3 := genPt_genStageHom Fb hproj hmono hM (hc' := hc') (hO := isOldPart_univ q A)
      (hO' := isOldPart_univ q' A') (fun _ _ ↦ trivial) p
    rw [← hpy, h3, OrdReal.leastVertex_map] at h2
    exact h2
  refine ⟨⟨p.1, hpO⟩, hp, Subtype.ext ?_⟩
  rw [genStageHom_val Fb hproj hmono hM hO hO' hold]
  exact congrArg Subtype.val hpy

end FibSurj

end MeshFamily

/-! ### Realizing completed degeneracies of general stages -/

section Stage

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {X' : Type u} [TopologicalSpace X'] {S' : Type v} {τ' : X' → S'}
  {B E B' E' C C' : Type w} [PartialOrder B] [PartialOrder E] [PartialOrder B'] [PartialOrder E']
  [PartialOrder C] [PartialOrder C'] [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
  {p : Bundle B E} {p' : Bundle B' E'} {α : B →o B'} {c : p.HomOver p' α}
  (hc : ∀ x, (c.fib x).IsEndSurj)
  {r : C →o B} {i : B →o C} (hri : ∀ x, r (i x) = x)
  {r' : C' →o B'} {i' : B' →o C'} (hri' : ∀ x, r' (i' x) = x)
  {β : C →o C'} (hβr : ∀ z, r' (β z) = α (r z)) (hβi : ∀ x, β (i x) = i' (α x))
  (hnew : ∀ y, β y ∈ range i' → y ∈ range i)
  {M : PCellModel τ C (range i)} {M' : PCellModel τ' C' (range i')} {f : StratMap τ τ'}
  (hM : M.Compat M' f β)
  [Fintype (p.pullback r).CplTot] [DecidableEq (p.pullback r).CplTot]
  [Fintype (p'.pullback r').CplTot] [DecidableEq (p'.pullback r').CplTot]

omit [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] [Fintype (p.pullback r).CplTot]
  [DecidableEq (p.pullback r).CplTot] [Fintype (p'.pullback r').CplTot]
  [DecidableEq (p'.pullback r').CplTot] in
include hβi in
/-- The completed map carries old elements to old elements. -/
lemma hold_crsStageMap' (e : (p.pullback r).CplTot) (he : e ∈ range (p.stageIncl r i hri)) :
    (c.crsStageMap hc hβr).toFun e ∈ range (p'.stageIncl r' i' hri') := by
  obtain ⟨g, rfl⟩ := he
  rw [c.crsStageMap_stageIncl hc hβr hri hri' hβi]
  exact ⟨_, rfl⟩

include hβi in
/-- **The realization of a completed map of general stages** (one stage): the realization of the
completion `c.crsStageMap` of `c`, which sends new ends to new ends, restricted to the old
elements. Unlike `stageHom`, it does not factor through the retraction. -/
def stageDegHom : (stageMesh p r hri M).Hom (stageMesh p' r' hri' M') f :=
  MeshFamily.genStageHom (fun c ↦ p.stage_fibre_isClosed c) (isOldPart_stage p hri)
    (fun c ↦ p'.stage_fibre_isClosed c) (isOldPart_stage p' hri') (c.crsStageMap hc hβr).toFun
    (fun e ↦ (c.crsStageMap hc hβr).proj_toFun e) (c.crsStageMap hc hβr).isFrameMono_fh
    (hold_crsStageMap' hc hri hri' hβr hβi) hM

omit [DecidableEq (p.pullback r).CplTot] in
/-- The realized completed stage map is compatible with the partial cellular models of the total
spaces, over the completed map. -/
theorem compat_stageDegHom :
    (stageModel p r hri M).Compat (stageModel p' r' hri' M')
      (stageDegHom hc hri hri' hβr hβi hM).toStratMap (c.crsStageMap hc hβr).toFun :=
  have h := MeshFamily.compat_genStageHom (hc := fun c ↦ p.stage_fibre_isClosed c)
    (hO := isOldPart_stage p hri) (hc' := fun c ↦ p'.stage_fibre_isClosed c)
    (hO' := isOldPart_stage p' hri') (c.crsStageMap hc hβr).toFun
    (fun e ↦ (c.crsStageMap hc hβr).proj_toFun e) (c.crsStageMap hc hβr).isFrameMono_fh
    (hold_crsStageMap' hc hri hri' hβr hβi) hM
  ⟨h.φ_apply, fun a ha ↦ h.lab_ι a ⟨ha, range_stageIncl_subset p hri ha⟩⟩

omit [DecidableEq (p.pullback r).CplTot] in
include hnew in
/-- **The realized completed stage map is surjective on fibres.** -/
theorem stageDegHom_fibSurj : (stageDegHom hc hri hri' hβr hβi hM).FibSurj := by
  have hs : ∀ y, Function.Surjective ((c.crsStageMap hc hβr).fib y).toFun :=
    fun y ↦ (c.crsStageMap_fib_isEndSurj hc hβr y).1
  exact MeshFamily.genStageHom_fibSurj _ _ _ hM ((c.crsStageMap hc hβr).toFun_bot hs)
    ((c.crsStageMap hc hβr).toFun_top hs) _ _ _
    fun _ _ h ↦ c.mem_range_of_crsStageMap hc hβr hri hri' hnew h

end Stage

/-! ### Towers -/

/-- A degeneracy of truss towers is fibrewise a surjection keeping end types. -/
lemma _root_.FCT.Truss.Tower.Hom.isEndSurj_of_degeneracy {T : Type w} [PartialOrder T]
    {S : Type w} [PartialOrder S] {X : OneTrussStr T} {Y : OneTrussStr S} {G : OneTrussStr.Hom X Y}
    (h : G.IsSingular ∧ Function.Surjective G.toFun ∧ G.SameEnds) : G.IsEndSurj :=
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- **The realization of a degeneracy of general truss towers that is surjective on fibres**
(DD arXiv:2112.14700 Prop 4.82 for degeneracies) over partial cellular models of completed
bases compatible with the completed base map `β`: the tower of realized completed stage maps. -/
def DegMshGenAux : {n : ℕ} → {B B' : PartOrd.{w}} → {T : Truss.Tower n B} →
    {T' : Truss.Tower n B'} → {α : B →o B'} → (c : T.Hom T' α) → c.IsDegeneracy →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → {i : B →o C} →
    {r : C →o B} → (hri : ∀ x, r (i x) = x) →
    {C' : Type w} → [PartialOrder C'] → [Fintype C'] → [DecidableEq C'] → {i' : B' →o C'} →
    {r' : C' →o B'} → (hri' : ∀ x, r' (i' x) = x) →
    {β : C →o C'} → (∀ z, r' (β z) = α (r z)) → (∀ x, β (i x) = i' (α x)) →
    {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    {M : PCellModel τ C (range i)} →
    {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} → {τ' : X' → S'} →
    {M' : PCellModel τ' C' (range i')} → {f : StratMap τ τ'} → M.Compat M' f β →
    (CMshGenAux T i r hri M).Hom (CMshGenAux T' i' r' hri' M') f
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, ⟨_, p, _⟩, ⟨_, p', _⟩, _, ⟨c, h⟩, ⟨hd, hh⟩, _, _, _, _, _, r, hri, _, _, _, _,
    _, r', hri', _, hβr, hβi, _, _, _, _, _, _, _, _, _, _, _, hM =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    letI := (p'.stage r').fintypeTotal
    letI : DecidableEq (p'.pullback r').CplTot := Classical.decEq _
    have hc : ∀ x, (c.fib x).IsEndSurj := fun x ↦ Tower.Hom.isEndSurj_of_degeneracy (hd x)
    ⟨stageDegHom hc hri hri' hβr hβi hM,
      DegMshGenAux h hh (stageRetr_stageIncl p hri) (stageRetr_stageIncl p' hri')
        (c.stageRetr_crsStageMap hc hβr) (c.crsStageMap_stageIncl hc hβr hri hri' hβi)
        (compat_stageDegHom hc hri hri' hβr hβi hM)⟩

/-- **The realization of a degeneracy is surjective on fibres** on every level. -/
theorem isFibSurj_DegMshGenAux : {n : ℕ} → {B B' : PartOrd.{w}} → {T : Truss.Tower n B} →
    {T' : Truss.Tower n B'} → {α : B →o B'} → (c : T.Hom T' α) → (hd : c.IsDegeneracy) →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → {i : B →o C} →
    {r : C →o B} → (hri : ∀ x, r (i x) = x) →
    {C' : Type w} → [PartialOrder C'] → [Fintype C'] → [DecidableEq C'] → {i' : B' →o C'} →
    {r' : C' →o B'} → (hri' : ∀ x, r' (i' x) = x) →
    {β : C →o C'} → (hβr : ∀ z, r' (β z) = α (r z)) → (hβi : ∀ x, β (i x) = i' (α x)) →
    (hnew : ∀ y, β y ∈ range i' → y ∈ range i) →
    {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    {M : PCellModel τ C (range i)} →
    {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} → {τ' : X' → S'} →
    {M' : PCellModel τ' C' (range i')} → {f : StratMap τ τ'} → (hM : M.Compat M' f β) →
    (DegMshGenAux c hd hri hri' hβr hβi hM).IsFibSurj
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, p, _⟩, ⟨_, p', _⟩, _, ⟨c, h⟩, ⟨hd, hh⟩, _, _, _, _, _, r, hri, _, _, _, _,
    _, r', hri', _, hβr, hβi, hnew, _, _, _, _, _, _, _, _, _, _, _, hM =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    letI := (p'.stage r').fintypeTotal
    letI : DecidableEq (p'.pullback r').CplTot := Classical.decEq _
    have hc : ∀ x, (c.fib x).IsEndSurj := fun x ↦ Tower.Hom.isEndSurj_of_degeneracy (hd x)
    ⟨stageDegHom_fibSurj hc hri hri' hβr hβi hnew hM,
      isFibSurj_DegMshGenAux h hh (stageRetr_stageIncl p hri) (stageRetr_stageIncl p' hri')
        (c.stageRetr_crsStageMap hc hβr) (c.crsStageMap_stageIncl hc hβr hri hri' hβi)
        (fun _ ↦ c.mem_range_of_crsStageMap hc hβr hri hri' hnew)
        (compat_stageDegHom hc hri hri' hβr hβi hM)⟩

/-- **The entrance path truss map of the realization is the degeneracy**: through the
isomorphisms `ETrs (CMsh T) ≅ T`, over compatible partial cellular models. -/
theorem isNatSq_etrsDegMshGenAux : {n : ℕ} → {B B' : PartOrd.{w}} → {T : Truss.Tower n B} →
    {T' : Truss.Tower n B'} → {α : B →o B'} → (c : T.Hom T' α) → (hd : c.IsDegeneracy) →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → {i : B →o C} →
    {r : C →o B} → (hri : ∀ x, r (i x) = x) →
    {C' : Type w} → [PartialOrder C'] → [Fintype C'] → [DecidableEq C'] → {i' : B' →o C'} →
    {r' : C' →o B'} → (hri' : ∀ x, r' (i' x) = x) →
    {β : C →o C'} → (hβr : ∀ z, r' (β z) = α (r z)) → (hβi : ∀ x, β (i x) = i' (α x)) →
    {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    {M : PCellModel τ C (range i)} →
    {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} → {τ' : X' → S'} →
    {M' : PCellModel τ' C' (range i')} → {f : StratMap τ τ'} → (hM : M.Compat M' f β) →
    [Fact (IsEntrAntisymm τ)] → [Fact (IsEntrAntisymm τ')] →
    (hΦ : (CMshGenAux T i r hri M).HasEntrBundles) →
    (hΦ' : (CMshGenAux T' i' r' hri' M').HasEntrBundles) →
    Tower.Hom.IsNatSq (ETrsGen.map hΦ hΦ' (DegMshGenAux c hd hri hri' hβr hβi hM))
      (etrsCMshGenAuxIso T i r hri M) (etrsCMshGenAuxIso T' i' r' hri' M') c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨E, p, _⟩, ⟨E', p', _⟩, _, ⟨c, h⟩, ⟨hd, hh⟩, _, _, _, _, i, r, hri, _, _, _, _,
    i', r', hri', _, hβr, hβi, _, _, _, _, M, _, _, _, _, M', _, hM, _, _, ⟨_, hΦ⟩, ⟨_, hΦ'⟩ => by
    let _ := (p.stage r).fintypeTotal
    let _ : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    let _ := (p'.stage r').fintypeTotal
    let _ : DecidableEq (p'.pullback r').CplTot := Classical.decEq _
    have hc : ∀ x, (c.fib x).IsEndSurj := fun x ↦ Tower.Hom.isEndSurj_of_degeneracy (hd x)
    refine ⟨fun e ↦ ?_, isNatSq_etrsDegMshGenAux h hh (stageRetr_stageIncl p hri)
      (stageRetr_stageIncl p' hri') (c.stageRetr_crsStageMap hc hβr)
      (c.crsStageMap_stageIncl hc hβr hri hri' hβi) (compat_stageDegHom hc hri hri' hβr hβi hM)
      hΦ hΦ'⟩
    set k := stageDegHom hc hri hri' hβr hβi hM
    have hk := compat_stageDegHom hc hri hri' hβr hβi hM
    change p'.stageRetr r' ((stageModel p' r' hri' M').cell (k.toStratMap.fpos e)) =
      c.toFun (p.stageRetr r ((stageModel p r hri M).cell e))
    have hmem : (c.crsStageMap hc hβr).toFun ((stageModel p r hri M).cell e) ∈
        range (p'.stageIncl r' i' hri') :=
      hold_crsStageMap' hc hri hri' hβr hβi _ ((stageModel p r hri M).cell e).2
    have hcell : ((stageModel p' r' hri' M').cell (k.toStratMap.fpos e) : _) =
        (c.crsStageMap hc hβr).toFun ((stageModel p r hri M).cell e) := by
      refine (stageModel p' r' hri' M').cell_eq hmem ?_
      change _ = k.lab e.1
      conv_rhs => rw [← (stageModel p r hri M).ι_cell e]
      exact (hk.lab_ι _ ((stageModel p r hri M).cell e).2).symm
    rw [hcell, c.stageRetr_crsStageMap hc hβr]

/-! ### Endpoint types of entrance path fibres -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)]
  {F : MeshFamily σ}

/-- **The fibre 1-truss over a stratum has a regular lower end exactly when the fibres of the
family over it have open lower ends.** -/
lemma fibStr_lOpen_iff (x : FPos σ) : (F.fibStr x).LOpen ↔ ¬ F.loClosed x.1 := by
  have hmin : ∀ t, (F.fibStr x).FLE (Fib.mk x le_rfl (minH_le_maxH x)) t := fun t ↦
    show F.minH x.1 ≤ ht t from (ht_mem t).1
  rw [OneTrussStr.lOpen_iff_dim_fmin, ← OneTrussStr.eq_fmin hmin, fibStr_dim, ht_mk]
  unfold minH
  by_cases h : F.loClosed x.1 <;> simp [h]

/-- **The fibre 1-truss over a stratum has a regular upper end exactly when the fibres of the
family over it have open upper ends.** -/
lemma fibStr_rOpen_iff (x : FPos σ) : (F.fibStr x).ROpen ↔ ¬ F.hiClosed x.1 := by
  have hmax : ∀ t, (F.fibStr x).FLE t (Fib.mk x (minH_le_maxH x) le_rfl) := fun t ↦
    show ht t ≤ F.maxH x.1 from (ht_mem t).2
  rw [OneTrussStr.rOpen_iff_dim_fmax, ← OneTrussStr.eq_fmax hmax, fibStr_dim, ht_mk]
  unfold maxH
  by_cases h : F.hiClosed x.1
  · obtain ⟨b, hb⟩ := x.2
    have hb : σ b = x.1 := hb
    have hpos := (F.hi_cut b (hb ▸ h)).1
    rw [hb] at hpos
    have : (2 * F.ncut x.1 - 1) % 2 ≠ 0 := by omega
    simp [h, this]
  · simp [h]

variable {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  [Fact (IsEntrAntisymm σ')] {F' : MeshFamily σ'} {f : StratMap σ σ'}

/-- **A map of 1-mesh families keeps endpoint types when its entrance path truss map does on every
fibre.** -/
lemma Hom.sameEnds_of_entrMap (c : Hom F F' f) (hF : F.IsEntrBundle) (hF' : F'.IsEntrBundle)
    (h : ∀ x, ((c.entrMap hF hF').fib x).SameEnds) : c.SameEnds := fun b ↦ by
  let x : FPos σ := ⟨σ b, b, rfl⟩
  have hfb : (f.fpos x).1 = σ' (f.toFun b) := by rw [f.comm]; rfl
  obtain ⟨hl, hr⟩ := h x
  change (F.fibStr x).LOpen ↔ (F'.fibStr (f.fpos x)).LOpen at hl
  change (F.fibStr x).ROpen ↔ (F'.fibStr (f.fpos x)).ROpen at hr
  rw [fibStr_lOpen_iff, fibStr_lOpen_iff, hfb, not_iff_not] at hl
  rw [fibStr_rOpen_iff, fibStr_rOpen_iff, hfb, not_iff_not] at hr
  exact ⟨hl, hr⟩

end MeshFamily

/-! ### Surjectivity on fibres of maps of mesh towers -/

namespace MeshTower

/-- Maps of mesh towers surjective on fibres compose. -/
theorem Hom.IsFibSurj.comp : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {B'' : Type u} → [TopologicalSpace B''] → {S'' : Type v} → {σ'' : B'' → S''} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {T'' : MeshTower n σ''} →
    {f : StratMap σ σ'} → {g : StratMap σ' σ''} → {h : T.Hom T' f} → {k : T'.Hom T'' g} →
    h.IsFibSurj → k.IsFibSurj → (h.comp k).IsFibSurj
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, f, _, ⟨_, _⟩, ⟨_, _⟩,
    ⟨hc, hh⟩, ⟨hd, hk⟩ =>
    ⟨fun b q hq ↦ by
      obtain ⟨q₁, hq₁, rfl⟩ := hd (f.toFun b) q hq
      obtain ⟨p, hp, rfl⟩ := hc b q₁ hq₁
      exact ⟨p, hp, rfl⟩, Hom.IsFibSurj.comp hh hk⟩

/-- **A map of mesh towers with an inverse is surjective on fibres**, given that the base map has a
left inverse. -/
theorem Hom.isFibSurj_of_inv : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} →
    {g : StratMap σ' σ} → (h : T.Hom T' f) → (k : T'.Hom T g) → (∀ b, g.toFun (f.toFun b) = b) →
    (h.comp k).Eqv (Hom.id T) → (k.comp h).Eqv (Hom.id T') → h.IsFibSurj
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩, hgf, ⟨hcd, hhk⟩,
    ⟨hdc, hkh⟩ =>
    ⟨fun b q hq ↦ ⟨d.toFun q, by rw [d.fst, hq, hgf], hdc q⟩,
      Hom.isFibSurj_of_inv h k hcd hhk hkh⟩

/-- **A map surjective on fibres whose entrance path truss map is a truss degeneracy is a mesh
degeneracy**, between mesh towers of any end types. -/
theorem Hom.isDegeneracy_of_etrs : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} →
    [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → (hΦ : T.HasEntrBundles) →
    (hΦ' : T'.HasEntrBundles) → {f : StratMap σ σ'} →
    (h : T.Hom T' f) → (ETrsGen.map hΦ hΦ' h).IsDegeneracy → h.IsFibSurj → h.IsDegeneracy
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨hE, hΦ⟩, ⟨hE', hΦ'⟩, _, ⟨c, h⟩,
    ⟨hd, hh⟩, ⟨hs, hhs⟩ =>
    ⟨⟨(c.isSingular_entrMap_iff hE hE').1
        ((Bundle.HomOver.isSingular_iff_fib _).2 fun x ↦ (hd x).1), hs,
      c.sameEnds_of_entrMap hE hE' fun x ↦ (hd x).2.2⟩,
      Hom.isDegeneracy_of_etrs hΦ hΦ' h hh hhs⟩

end MeshTower

/-! ### Fullness on degeneracies -/

namespace NMesh

variable {n : ℕ}

/-- **Every degeneracy of the entrance path trusses of `n`-meshes with monotone regular ends is the
entrance path truss map of a map surjective on fibres**: the realization `DegMshGenAux` of the
degeneracy between the classifying meshes, conjugated by the isomorphisms of conservativity. -/
theorem exists_fibSurj_etrs_of_regEndsMono (M M' : NMesh n) (hM : M.IsBundleTower)
    (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono)
    (hU' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsDegeneracy) :
    ∃ h : M.Hom M' (StratMap.id pointStrat), h.IsFibSurj ∧ ETrsGen.map _ _ h = c := by
  let hΦ := MeshTower.hasEntrBundles_of_isBundleTower M hM hL
  let hΦ' := MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL'
  let U := ETrsGen M hΦ
  let U' := ETrsGen M' hΦ'
  let N := fposPointModel.{0, 0}.toPCell
  obtain ⟨a, a', ha, ha', na, -⟩ := exists_iso_CMshGenAux M hM hL hΦ U hU OrderHom.id OrderHom.id
    (fun _ ↦ rfl) (fun _ ↦ isLowerSet_range_id) N (StratHomeo.refl pointStrat)
    ((Tower.Iso.refl U).cast (DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _))
    (hasEntrBundles_CMshGenAux U _ _ _ N)
  obtain ⟨b, b', hb, hb', -, nb'⟩ := exists_iso_CMshGenAux M' hM' hL' hΦ' U' hU' OrderHom.id
    OrderHom.id (fun _ ↦ rfl) (fun _ ↦ isLowerSet_range_id) N (StratHomeo.refl pointStrat)
    ((Tower.Iso.refl U').cast (DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _))
    (hasEntrBundles_CMshGenAux U' _ _ _ N)
  let g := DegMshGenAux c hc (i := OrderHom.id) (r := OrderHom.id) (fun _ ↦ rfl)
    (i' := OrderHom.id) (r' := OrderHom.id) (fun _ ↦ rfl) (β := OrderHom.id) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (M := N) (M' := N) PCellModel.compat_fposPointModel
  refine ⟨a.comp (g.comp b'), ?_, ?_⟩
  · exact (MeshTower.Hom.isFibSurj_of_inv a a' (fun _ ↦ rfl) ha ha').comp
      ((isFibSurj_DegMshGenAux c hc (i := OrderHom.id) (r := OrderHom.id) (fun _ ↦ rfl)
        (i' := OrderHom.id) (r' := OrderHom.id) (fun _ ↦ rfl) (β := OrderHom.id) (fun _ ↦ rfl)
        (fun _ ↦ rfl) (fun y _ ↦ ⟨y, rfl⟩) PCellModel.compat_fposPointModel).comp
        (MeshTower.Hom.isFibSurj_of_inv b' b (fun _ ↦ rfl) hb' hb))
  have hnat := na.comp ((isNatSq_etrsDegMshGenAux c hc (i := OrderHom.id) (r := OrderHom.id)
    (fun _ ↦ rfl) (i' := OrderHom.id) (r' := OrderHom.id) (fun _ ↦ rfl) (β := OrderHom.id)
    (fun _ ↦ rfl) (fun _ ↦ rfl) PCellModel.compat_fposPointModel
    (hasEntrBundles_CMshGenAux U _ _ _ N) (hasEntrBundles_CMshGenAux U' _ _ _ N)).comp nb')
  have hE := Tower.Hom.IsNatSq.eqv_of_refl
    (Tower.Hom.IsNatSq.of_cast_right _ (Tower.Hom.IsNatSq.of_cast_left _ hnat))
  rw [Tower.Hom.id_comp, Tower.Hom.comp_id] at hE
  have e₁ : ETrsGen.map hΦ hΦ' (a.comp (g.comp b')) =
      (ETrsGen.map hΦ (hasEntrBundles_CMshGenAux U _ _ _ N) a).comp
        ((ETrsGen.map _ (hasEntrBundles_CMshGenAux U' _ _ _ N) g).comp
          (ETrsGen.map _ hΦ' b')) :=
    (ETrsGen.map_comp hΦ (hasEntrBundles_CMshGenAux U _ _ _ N) hΦ' a (g.comp b')).trans
      (congrArg _ (ETrsGen.map_comp _ (hasEntrBundles_CMshGenAux U' _ _ _ N) hΦ' g b'))
  rw [← e₁] at hE
  exact Tower.Hom.eq_of_eqv _ _ hE

/-- **Fullness of `ETrs` on degeneracies of `n`-meshes with monotone regular ends**, of any end
types: every degeneracy of the entrance path trusses of `n`-meshes with singular limits whose
entrance path trusses have monotone regular ends below the top is the entrance path truss map of a
mesh degeneracy. -/
theorem exists_isDegeneracy_etrs_of_regEndsMono (M M' : NMesh n) (hM : M.IsBundleTower)
    (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono)
    (hU' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsDegeneracy) :
    ∃ h : M.Hom M' (StratMap.id pointStrat), h.IsDegeneracy ∧ ETrsGen.map _ _ h = c := by
  obtain ⟨h, hs, rfl⟩ := exists_fibSurj_etrs_of_regEndsMono M M' hM hM' hL hL' hU hU' c hc
  exact ⟨h, MeshTower.Hom.isDegeneracy_of_etrs _ _ h hc hs, rfl⟩

/-- **Fullness of `ETrs` on degeneracies of `n`-meshes, `n ≤ 2`**, of any end types with singular
limits. -/
theorem exists_isDegeneracy_etrs_of_le_two (hn : n ≤ 2) (M M' : NMesh n)
    (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsDegeneracy) :
    ∃ h : M.Hom M' (StratMap.id pointStrat), h.IsDegeneracy ∧ ETrsGen.map _ _ h = c :=
  exists_isDegeneracy_etrs_of_regEndsMono M M' hM hM' hL hL' (Tower.regEndsMono_of_le_two _ hn)
    (Tower.regEndsMono_of_le_two _ hn) c hc

/-- **Fullness of `ETrs` on degeneracies of open `n`-meshes**: every degeneracy of the entrance
path trusses of open `n`-meshes with singular limits is the entrance path truss map of a mesh
degeneracy. -/
theorem exists_isDegeneracy_etrs_open (M M' : NMesh n) (hM : M.IsOpenTower)
    (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id)
    (hc : c.IsDegeneracy) :
    ∃ h : M.Hom M' (StratMap.id pointStrat), h.IsDegeneracy ∧ ETrsGen.map _ _ h = c :=
  exists_isDegeneracy_etrs_of_regEndsMono M M' (MeshTower.isBundleTower_of_isOpenTower hM)
    (MeshTower.isBundleTower_of_isOpenTower hM') hL hL'
    (Tower.regEndsMono_of_isOpen _ (isOpen_ETrsGen M hM _))
    (Tower.regEndsMono_of_isOpen _ (isOpen_ETrsGen M' hM' _)) c hc

/-! ### Mesh degeneracies of open `n`-meshes -/

/-- **Weak faithfulness and fullness on mesh degeneracies of open `n`-meshes** (DD Rmk 4.101 for
degeneracies, open case): over every degeneracy of entrance path trusses the fibre of `ETrs` on
mesh degeneracies is nonempty and contractible. -/
theorem contractibleSpace_degMshFib_open_full (M M' : NMesh n) (hM : M.IsOpenTower)
    (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id)
    (hc : c.IsDegeneracy) :
    (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c) := by
  obtain ⟨h, hh, he⟩ := exists_isDegeneracy_etrs_open M M' hM hM' hL hL' c hc
  have hne : (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty :=
    ⟨⟨h.data, h, hh, rfl⟩, (MeshTower.etrsDegMsh_eq _ _ _ h rfl).trans he⟩
  exact ⟨hne, contractibleSpace_degMshFib_open M M' hM hM' hL hL' c hne⟩

section DegOpen

variable (M M' : NMesh n) (hM : M.IsOpenTower) (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits)
  (hL' : M'.HasSingularLimits)

/-- The degeneracies of the entrance path trusses of two open `n`-meshes with singular limits, as a
discrete space. -/
def DegTrussHomOpen : Type :=
  {c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id //
      c.IsDegeneracy}

instance : TopologicalSpace (DegTrussHomOpen M M' hM hM' hL hL') := ⊥

instance : DiscreteTopology (DegTrussHomOpen M M' hM hM' hL hL') := ⟨rfl⟩

/-- The entrance path truss functor on mesh degeneracies of open `n`-meshes, into the discrete
space of truss degeneracies; continuous by DD Prop 4.82 (`isLocallyConstant_etrsDegMsh`). -/
def etrsDegMshMapOpen :
    C(MeshTower.DegMshHomSp M M' (StratMap.id pointStrat), DegTrussHomOpen M M' hM hM' hL hL') where
  toFun e := ⟨MeshTower.etrsDegMsh _ _ e, MeshTower.etrsDegMsh_isDegeneracy _ _ e⟩
  continuous_toFun := by
    refine continuous_discrete_rng.2 fun b ↦ ?_
    convert (MeshTower.isLocallyConstant_etrsDegMsh
      (MeshTower.hasEntrBundles_of_isOpenTower hM hL)
      (MeshTower.hasEntrBundles_of_isOpenTower hM' hL') (f := StratMap.id pointStrat)).isOpen_fiber
      b.1 using 1
    ext e
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

lemma preimage_etrsDegMshMapOpen (d : DegTrussHomOpen M M' hM hM' hL hL') :
    etrsDegMshMapOpen M M' hM hM' hL hL' ⁻¹' {d} =
      MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ d.1 := by
  ext e
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

/-- **The space of mesh degeneracies of open `n`-meshes with singular limits is homotopy
equivalent, through `ETrs`, to the discrete set of degeneracies of their entrance path trusses**
(DD Rmk 4.101 and Prop 4.82, open case). -/
theorem etrsDegMshMapOpen_homotopyEquiv : ∃ g : C(DegTrussHomOpen M M' hM hM' hL hL',
      MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)),
    (g.comp (etrsDegMshMapOpen M M' hM hM' hL hL')).Homotopic (ContinuousMap.id _) ∧
      ((etrsDegMshMapOpen M M' hM hM' hL hL').comp g).Homotopic (ContinuousMap.id _) :=
  exists_homotopyEquiv_of_fibres _ fun d ↦ by
    have := (contractibleSpace_degMshFib_open_full M M' hM hM' hL hL' d.1 d.2).2
    exact (Homeomorph.setCongr (preimage_etrsDegMshMapOpen M M' hM hM' hL hL' d)).contractibleSpace

/-- **The path components of the space of mesh degeneracies of open `n`-meshes with singular limits
are the degeneracies of their entrance path trusses.** -/
def zerothHomotopyDegOpenEquiv :
    ZerothHomotopy (MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) ≃
      DegTrussHomOpen M M' hM hM' hL hL' :=
  zerothHomotopyEquivOfFibres (etrsDegMshMapOpen M M' hM hM' hL hL')
    (fun d ↦ by
      obtain ⟨⟨e, he⟩, -⟩ := contractibleSpace_degMshFib_open_full M M' hM hM' hL hL' d.1 d.2
      exact ⟨e, Subtype.ext he⟩)
    (fun a b hab ↦ by
      have hfib := (contractibleSpace_degMshFib_open_full M M' hM hM' hL hL' _
        (etrsDegMshMapOpen M M' hM hM' hL hL' b).2).2
      have ha : a ∈ MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _
          (etrsDegMshMapOpen M M' hM hM' hL hL' b).1 := congrArg Subtype.val hab
      exact (PathConnectedSpace.joined (⟨a, ha⟩ : MeshTower.DegMshFib _ _ _) ⟨b, rfl⟩).map
        continuous_subtypeVal)

@[simp] lemma zerothHomotopyDegOpenEquiv_mk
    (e : MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) :
    zerothHomotopyDegOpenEquiv M M' hM hM' hL hL' (ZerothHomotopy.mk e) =
      etrsDegMshMapOpen M M' hM hM' hL hL' e := rfl

include hM hM' hL hL' in
/-- **All homotopy groups of the space of mesh degeneracies of open `n`-meshes with singular limits
vanish**, at every base point and in every positive dimension. -/
theorem subsingleton_homotopyGroup_deg_open (N : Type w) [Nonempty N]
    (e : MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) :
    Subsingleton (HomotopyGroup N (MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) e) := by
  have hx : e ∈ MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _
      (MeshTower.etrsDegMsh (MeshTower.hasEntrBundles_of_isOpenTower hM hL)
        (MeshTower.hasEntrBundles_of_isOpenTower hM' hL') e) := rfl
  obtain ⟨K⟩ := MeshTower.nonempty_homotopyRel_degMshFib_open hM (M.hasPCells hM hL)
    (MeshTower.isBundleTower_of_isOpenTower hM') hL' _ _ _ ⟨e, hx⟩
  have := subsingleton_homotopyGroup_of_homotopyRel K N
  exact subsingleton_homotopyGroup_of_subset (etrsDegMshMapOpen M M' hM hM' hL hL').continuous hx
    (fun y hy ↦ congrArg Subtype.val hy) N

end DegOpen

/-! ### Mesh degeneracies of mixed `n`-meshes -/

section DegMixed

variable (M M' : NMesh n) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower)
  (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
  (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono)
  (hU' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)

include hU hU' in
/-- **Weak faithfulness and fullness on mesh degeneracies of mixed `n`-meshes** (DD Rmk 4.101 for
degeneracies): for `n`-meshes with singular limits whose entrance path trusses have monotone
regular ends below the top, when the stage totals of the source are locally compact, over every
degeneracy of entrance path trusses the fibre of `ETrs` on mesh degeneracies is nonempty and
contractible. -/
theorem contractibleSpace_degMshFib_mixed_full (hLC : M.HasLCTotals)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsDegeneracy) :
    (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c) := by
  obtain ⟨h, hh, he⟩ := exists_isDegeneracy_etrs_of_regEndsMono M M' hM hM' hL hL' hU hU' c hc
  have hne : (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty :=
    ⟨⟨h.data, h, hh, rfl⟩, (MeshTower.etrsDegMsh_eq _ _ _ h rfl).trans he⟩
  exact ⟨hne, contractibleSpace_degMshFib_mixed M M' hM hM' hL hL' hU hLC c hne⟩

/-- The degeneracies of the entrance path trusses of two `n`-meshes with singular limits, as a
discrete space. -/
def DegTrussHomMixed : Type :=
  {c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id //
      c.IsDegeneracy}

instance : TopologicalSpace (DegTrussHomMixed M M' hM hM' hL hL') := ⊥

instance : DiscreteTopology (DegTrussHomMixed M M' hM hM' hL hL') := ⟨rfl⟩

/-- The entrance path truss functor on mesh degeneracies of `n`-meshes with singular limits, into
the discrete space of truss degeneracies; continuous by DD Prop 4.82
(`isLocallyConstant_etrsDegMsh`). -/
def etrsDegMshMapMixed :
    C(MeshTower.DegMshHomSp M M' (StratMap.id pointStrat), DegTrussHomMixed M M' hM hM' hL hL')
    where
  toFun e := ⟨MeshTower.etrsDegMsh _ _ e, MeshTower.etrsDegMsh_isDegeneracy _ _ e⟩
  continuous_toFun := by
    refine continuous_discrete_rng.2 fun b ↦ ?_
    convert (MeshTower.isLocallyConstant_etrsDegMsh
      (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)
      (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')
      (f := StratMap.id pointStrat)).isOpen_fiber b.1 using 1
    ext e
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

lemma preimage_etrsDegMshMapMixed (d : DegTrussHomMixed M M' hM hM' hL hL') :
    etrsDegMshMapMixed M M' hM hM' hL hL' ⁻¹' {d} =
      MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ d.1 := by
  ext e
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

variable (hLC : M.HasLCTotals)

include hU hU' hLC in
/-- **The space of mesh degeneracies of mixed `n`-meshes is homotopy equivalent, through `ETrs`,
to the discrete set of degeneracies of their entrance path trusses**, under the hypotheses of
`contractibleSpace_degMshFib_mixed_full` (DD Rmk 4.101 and Prop 4.82). -/
theorem etrsDegMshMapMixed_homotopyEquiv : ∃ g : C(DegTrussHomMixed M M' hM hM' hL hL',
      MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)),
    (g.comp (etrsDegMshMapMixed M M' hM hM' hL hL')).Homotopic (ContinuousMap.id _) ∧
      ((etrsDegMshMapMixed M M' hM hM' hL hL').comp g).Homotopic (ContinuousMap.id _) :=
  exists_homotopyEquiv_of_fibres _ fun d ↦ by
    have := (contractibleSpace_degMshFib_mixed_full M M' hM hM' hL hL' hU hU' hLC d.1 d.2).2
    exact (Homeomorph.setCongr
      (preimage_etrsDegMshMapMixed M M' hM hM' hL hL' d)).contractibleSpace

/-- **The path components of the space of mesh degeneracies of mixed `n`-meshes are the
degeneracies of their entrance path trusses**, under the hypotheses of
`contractibleSpace_degMshFib_mixed_full`. -/
def zerothHomotopyDegMixedEquiv :
    ZerothHomotopy (MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) ≃
      DegTrussHomMixed M M' hM hM' hL hL' :=
  zerothHomotopyEquivOfFibres (etrsDegMshMapMixed M M' hM hM' hL hL')
    (fun d ↦ by
      obtain ⟨⟨e, he⟩, -⟩ :=
        contractibleSpace_degMshFib_mixed_full M M' hM hM' hL hL' hU hU' hLC d.1 d.2
      exact ⟨e, Subtype.ext he⟩)
    (fun a b hab ↦ by
      have hfib := (contractibleSpace_degMshFib_mixed_full M M' hM hM' hL hL' hU hU' hLC _
        (etrsDegMshMapMixed M M' hM hM' hL hL' b).2).2
      have ha : a ∈ MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _
          (etrsDegMshMapMixed M M' hM hM' hL hL' b).1 := congrArg Subtype.val hab
      exact (PathConnectedSpace.joined (⟨a, ha⟩ : MeshTower.DegMshFib _ _ _) ⟨b, rfl⟩).map
        continuous_subtypeVal)

@[simp] lemma zerothHomotopyDegMixedEquiv_mk
    (e : MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) :
    zerothHomotopyDegMixedEquiv M M' hM hM' hL hL' hU hU' hLC (ZerothHomotopy.mk e) =
      etrsDegMshMapMixed M M' hM hM' hL hL' e := rfl

include hM hM' hL hL' hU hLC in
/-- **All homotopy groups of the space of mesh degeneracies of mixed `n`-meshes vanish**, at every
base point and in every positive dimension, when the source has monotone regular ends and locally
compact stage totals. -/
theorem subsingleton_homotopyGroup_deg_mixed (N : Type w) [Nonempty N]
    (e : MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) :
    Subsingleton (HomotopyGroup N (MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) e) := by
  have hx : e ∈ MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _
      (MeshTower.etrsDegMsh (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)
        (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL') e) := rfl
  obtain ⟨K⟩ := MeshTower.nonempty_homotopyRel_degMshFib_lc hLC
    (M.hasPCells_of_regEndsMono hM hL hU) hM' hL' _ _ _ ⟨e, hx⟩
  have := subsingleton_homotopyGroup_of_homotopyRel K N
  exact subsingleton_homotopyGroup_of_subset (etrsDegMshMapMixed M M' hM hM' hL hL').continuous
    hx (fun y hy ↦ congrArg Subtype.val hy) N

end DegMixed

end NMesh

/-- **`ETrs` on mesh degeneracies of open `n`-meshes is a weak equivalence onto truss
degeneracies**: for open `n`-meshes `M`, `M'` with singular limits, the map `ETrs` from the space
of mesh degeneracies `M → M'` to the discrete set of degeneracies of entrance path trusses is a
homotopy equivalence and a bijection on path components, and all homotopy groups of positive
dimension of the space of mesh degeneracies vanish. -/
def MeshDegWeakEquivOpen (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsOpenTower) (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits),
    (∃ g : C(NMesh.DegTrussHomOpen M M' hM hM' hL hL',
        MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)),
      (g.comp (NMesh.etrsDegMshMapOpen M M' hM hM' hL hL')).Homotopic (ContinuousMap.id _) ∧
        ((NMesh.etrsDegMshMapOpen M M' hM hM' hL hL').comp g).Homotopic (ContinuousMap.id _)) ∧
    (∃ E : ZerothHomotopy (MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) ≃
        NMesh.DegTrussHomOpen M M' hM hM' hL hL',
      ∀ e, E (ZerothHomotopy.mk e) = NMesh.etrsDegMshMapOpen M M' hM hM' hL hL' e) ∧
    ∀ (N : Type) [Nonempty N] (e : MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)),
      Subsingleton (HomotopyGroup N (MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) e)

/-- `ETrs` on mesh degeneracies of open `n`-meshes is a weak equivalence onto truss
degeneracies. -/
theorem meshDegWeakEquivOpen (n : ℕ) : MeshDegWeakEquivOpen n := fun M M' hM hM' hL hL' ↦
  ⟨NMesh.etrsDegMshMapOpen_homotopyEquiv M M' hM hM' hL hL',
    ⟨NMesh.zerothHomotopyDegOpenEquiv M M' hM hM' hL hL', fun _ ↦ rfl⟩,
    fun N _ e ↦ NMesh.subsingleton_homotopyGroup_deg_open M M' hM hM' hL hL' N e⟩

/-- **`ETrs` on mesh degeneracies of mixed `n`-meshes is a weak equivalence onto truss
degeneracies**: for `n`-meshes `M`, `M'` with singular limits whose entrance path trusses have
monotone regular ends below the top, when the stage totals of `M` are locally compact, the map
`ETrs` from the space of mesh degeneracies `M → M'` to the discrete set of degeneracies of entrance
path trusses is a homotopy equivalence and a bijection on path components, and all homotopy groups
of positive dimension of the space of mesh degeneracies vanish. -/
def MeshDegWeakEquivMixed (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits),
    (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono →
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono →
    M.HasLCTotals →
    (∃ g : C(NMesh.DegTrussHomMixed M M' hM hM' hL hL',
        MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)),
      (g.comp (NMesh.etrsDegMshMapMixed M M' hM hM' hL hL')).Homotopic (ContinuousMap.id _) ∧
        ((NMesh.etrsDegMshMapMixed M M' hM hM' hL hL').comp g).Homotopic (ContinuousMap.id _)) ∧
    (∃ E : ZerothHomotopy (MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) ≃
        NMesh.DegTrussHomMixed M M' hM hM' hL hL',
      ∀ e, E (ZerothHomotopy.mk e) = NMesh.etrsDegMshMapMixed M M' hM hM' hL hL' e) ∧
    ∀ (N : Type) [Nonempty N] (e : MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)),
      Subsingleton (HomotopyGroup N (MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) e)

/-- `ETrs` on mesh degeneracies of mixed `n`-meshes is a weak equivalence onto truss
degeneracies. -/
theorem meshDegWeakEquivMixed (n : ℕ) : MeshDegWeakEquivMixed n :=
  fun M M' hM hM' hL hL' hU hU' hLC ↦
    ⟨NMesh.etrsDegMshMapMixed_homotopyEquiv M M' hM hM' hL hL' hU hU' hLC,
      ⟨NMesh.zerothHomotopyDegMixedEquiv M M' hM hM' hL hL' hU hU' hLC, fun _ ↦ rfl⟩,
      fun N _ e ↦ NMesh.subsingleton_homotopyGroup_deg_mixed M M' hM hM' hL hL' hU hLC N e⟩

end FCT.Mesh
