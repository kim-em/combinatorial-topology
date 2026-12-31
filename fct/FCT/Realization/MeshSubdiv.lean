module

public import FCT.Realization.HomCrsMsh

/-!
# Framed subdivisions as mesh coarsenings, up to homotopy truss coarsenings

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Rmk 4.101, Term 4.135,
Cor 4.137 and Cor 4.71, for closed `n`-meshes.

* `MeshTower.Hom.IsCoarsening.comp`, `MeshTower.Hom.isCoarsening_of_inv`: mesh coarsenings compose,
  and maps with an inverse up to `Eqv` are mesh coarsenings.
* **`NMesh.exists_isCoarsening_etrs`**: every coarsening of the entrance path trusses of two closed
  `n`-meshes is the entrance path truss map of a mesh coarsening (F7's classifying mesh coarsening
  `CrsMshAux`, conjugated by the isomorphisms of conservativity). With
  `contractibleSpace_crsMshFib_nmesh`: the fibres of `ETrs` on mesh coarsenings of closed
  `n`-meshes over truss coarsenings are nonempty and contractible.
* `exists_homotopyEquiv_of_fibres`: a map onto a discrete space with contractible fibres is a
  homotopy equivalence.
* **`NMesh.etrsCrsMshMap_homotopyEquiv`**, **`NMesh.zerothHomotopyCrsEquiv`**,
  **`NMesh.subsingleton_homotopyGroup_crs`**: the space of mesh coarsenings of closed `n`-meshes is
  homotopy equivalent, through `ETrs`, to the discrete set of (endpoint-preserving) coarsenings of
  their entrance path trusses; so `ETrs` is a bijection on path components and all higher homotopy
  groups vanish.
* `NMesh.SubDiv M' M` (DD Term 4.135: the space of framed subdivisions is the space of mesh
  coarsenings), **`MeshSubdivWeakEquiv n`**, **`meshSubdivWeakEquiv`** (DD Cor 4.137, with target a
  mesh cell; the proof does not use that the target is a cell), and **`MeshSubdivClassifying n`**,
  **`meshSubdivClassifying`** (DD Cor 4.71: every framed regular cell is the mesh complex of a mesh
  cell, whose framed subdivisions are up to homotopy the truss coarsenings onto its truss).

**Narrowings.** DD define framed subdivisions of framed regular cells through the classifying
stratifications of cell complexes and cell inclusions (Defn 4.131); Cor 4.134 identifies them with
mesh coarsenings of cell meshes, and Term 4.135 then defines the space of subdivisions as the space
of mesh coarsenings. Here the space of subdivisions is taken to be the space of mesh coarsenings of
closed `n`-meshes, with sources any closed `n`-mesh. Cor 4.134 itself, for cell meshes of
combinatorially flat complexes and levelwise injective cellwise maps, is `isFramedSubdivInj_iff`
(FCT/Realization/TowerGlue.lean); Cor 4.137 for cell meshes, with target the truss coarsenings
`𝔗 Y → 𝔗 X`, is `cellSubDivTrussWeakEquiv` (FCT/Realization/CellSubdiv.lean). Truss coarsenings of
closed
trusses are automatically endpoint-preserving; the discrete set is stated with both conditions.
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Truss FCT.Geometry CategoryTheory

namespace FCT.Mesh

universe u v w

/-! ### Maps onto discrete spaces with contractible fibres -/

/-- **A continuous map onto a discrete space with contractible fibres is a homotopy equivalence**
(the fibres are open, so the contractions of the fibres glue). -/
theorem exists_homotopyEquiv_of_fibres {X : Type u} [TopologicalSpace X] {D : Type v}
    [TopologicalSpace D] [DiscreteTopology D] (φ : C(X, D))
    (hφ : ∀ d, ContractibleSpace (φ ⁻¹' {d})) :
    ∃ g : C(D, X), (g.comp φ).Homotopic (ContinuousMap.id X) ∧
      (φ.comp g).Homotopic (ContinuousMap.id D) := by
  choose y hy using fun d ↦ (contractible_iff_id_nullhomotopic _).1 (hφ d)
  let K := fun d ↦ (hy d).some
  let g : C(D, X) := ⟨fun d ↦ (y d).1, continuous_of_discreteTopology⟩
  refine ⟨g, ?_, ?_⟩
  · let H : unitInterval × X → X := fun p ↦ (K (φ p.2) (p.1, ⟨p.2, rfl⟩)).1
    have key : ∀ (d : D) (t : unitInterval) (x : X) (h : φ x = d),
        H (t, x) = (K d (t, ⟨x, h⟩)).1 := by
      intro d t x h
      subst h
      rfl
    have hH : Continuous H := by
      refine continuous_iff_continuousAt.2 fun p ↦ ?_
      set d := φ p.2
      set U := (univ : Set unitInterval) ×ˢ (φ ⁻¹' {d})
      have hU : IsOpen U := isOpen_univ.prod ((isOpen_discrete _).preimage φ.continuous)
      have hp : p ∈ U := ⟨trivial, rfl⟩
      refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hp)
      rw [continuousOn_iff_continuous_domRestrict]
      have e : U.domRestrict H = fun v ↦ (K d (v.1.1, ⟨v.1.2, v.2.2⟩)).1 :=
        funext fun v ↦ key d v.1.1 v.1.2 v.2.2
      rw [e]
      refine continuous_subtypeVal.comp ((K d).continuous.comp ?_)
      exact (continuous_fst.comp continuous_subtypeVal).prodMk
        ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
    refine ⟨(ContinuousMap.Homotopy.mk ⟨H, hH⟩ (fun x ↦ ?_) (fun x ↦ ?_)).symm⟩
    · change (K (φ x) (0, ⟨x, rfl⟩)).1 = x
      rw [ContinuousMap.Homotopy.apply_zero]
      rfl
    · change (K (φ x) (1, ⟨x, rfl⟩)).1 = (y (φ x)).1
      rw [ContinuousMap.Homotopy.apply_one]
      rfl
  · have : φ.comp g = ContinuousMap.id _ := ContinuousMap.ext fun d ↦ (y d).2
    rw [this]

/-! ### Composing mesh coarsenings -/

namespace MeshTower

/-- **Mesh coarsenings compose.** -/
theorem Hom.IsCoarsening.comp : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {B'' : Type u} → [TopologicalSpace B''] → {S'' : Type v} → {σ'' : B'' → S''} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {T'' : MeshTower n σ''} →
    {f : StratMap σ σ'} → {g : StratMap σ' σ''} → {h : T.Hom T' f} → {k : T'.Hom T'' g} →
    h.IsCoarsening → k.IsCoarsening → (h.comp k).IsCoarsening
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨c, _⟩, ⟨d, _⟩,
    ⟨⟨e, he⟩, hh⟩, ⟨⟨e', he'⟩, hk⟩ =>
    ⟨⟨e.trans e', fun z ↦ by
      change e' (e z) = d.toFun (c.toFun z)
      rw [he, he']⟩, Hom.IsCoarsening.comp hh hk⟩

/-- **Maps of mesh towers with an inverse up to `Eqv` are mesh coarsenings.** -/
theorem Hom.isCoarsening_of_inv : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} →
    {g : StratMap σ' σ} → (h : T.Hom T' f) → (k : T'.Hom T g) → (h.comp k).Eqv (Hom.id T) →
    (k.comp h).Eqv (Hom.id T') → h.IsCoarsening
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩, ⟨hcd, hhk⟩,
    ⟨hdc, hkh⟩ =>
    ⟨⟨{ toFun := c.toFun
        invFun := d.toFun
        left_inv := hcd
        right_inv := hdc
        continuous_toFun := c.continuous
        continuous_invFun := d.continuous }, fun _ ↦ rfl⟩,
      Hom.isCoarsening_of_inv h k hhk hkh⟩

end MeshTower

/-! ### Fullness of `ETrs` on coarsenings of closed meshes -/

lemma CellModel.crsCompat_fposPointModel :
    fposPointModel.{0, 0}.CrsCompat fposPointModel.{0, 0} (CrsMap.refl pointStrat) OrderHom.id where
  leastVertex_apply _ := rfl
  lab_ι _ := rfl

/-- Coarsenings of truss towers transport along equalities of towers. -/
lemma Tower.Hom.isCoarsening_of_heq {n : ℕ} {B B' : PartOrd.{u}} {T₁ T₂ : Truss.Tower n B}
    {T₁' T₂' : Truss.Tower n B'} {α : B →o B'} (e : T₁ = T₂) (e' : T₁' = T₂') {c₁ : T₁.Hom T₁' α}
    {c₂ : T₂.Hom T₂' α} (h : c₁ ≍ c₂) (hc : c₁.IsCoarsening) : c₂.IsCoarsening := by
  subst e e'
  rwa [← eq_of_heq h]

namespace NMesh

variable {n : ℕ}

/-- **Every coarsening of the entrance path trusses of two closed `n`-meshes is the entrance path
truss map of a mesh coarsening** (DD Constr 4.123 with Prop 4.83): the classifying mesh coarsening
of the truss coarsening between the classifying meshes, conjugated by the isomorphisms of
conservativity, which are mesh coarsenings. -/
theorem exists_isCoarsening_etrs (M M' : NMesh n) (hM : M.IsClosedTower)
    (hM' : M'.IsClosedTower)
    (c : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id) (hc : c.IsCoarsening) :
    ∃ h : M.Hom M' (StratMap.id pointStrat), h.IsCoarsening ∧ ETrsGen.map _ _ h = c := by
  set U := ETrs M hM
  set U' := ETrs M' hM'
  have hU : U.IsClosed := isClosed_ETrs M hM
  have hU' : U'.IsClosed := isClosed_ETrs M' hM'
  obtain ⟨a, a', ha, ha', na, -⟩ := exists_iso_CMshAux M hM U hU fposPointModel
    (StratHomeo.refl pointStrat) ((Tower.Iso.refl U).cast fposIso_point_eq)
  obtain ⟨b, b', hb, hb', -, nb'⟩ := exists_iso_CMshAux M' hM' U' hU' fposPointModel
    (StratHomeo.refl pointStrat) ((Tower.Iso.refl U').cast fposIso_point_eq)
  have hty : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id = U.Hom U' OrderHom.id := by
    rw [eTrsGen_eq_eTrs, eTrsGen_eq_eTrs]
  set c₀ : U.Hom U' OrderHom.id := cast hty c
  have hc₀ : c₀.IsCoarsening := Tower.Hom.isCoarsening_of_heq (eTrsGen_eq_eTrs M hM)
    (eTrsGen_eq_eTrs M' hM') (cast_heq hty c).symm hc
  let g := CrsMshAux hU hU' c₀ hc₀ CellModel.crsCompat_fposPointModel
  refine ⟨a.comp (g.comp b'), ?_, ?_⟩
  · exact (MeshTower.Hom.isCoarsening_of_inv a a' ha ha').comp
      ((isCoarsening_CrsMshAux hU hU' c₀ hc₀ CellModel.crsCompat_fposPointModel).comp
        (MeshTower.Hom.isCoarsening_of_inv b' b hb' hb))
  have hnat := na.comp ((isNatSq_etrsCrsMshAux hU hU' c₀ hc₀ CellModel.crsCompat_fposPointModel
    (isClosedTower_CMshAux U hU fposPointModel) (isClosedTower_CMshAux U' hU' fposPointModel)).comp
    nb')
  have hE := Tower.Hom.IsNatSq.eqv_of_refl
    (Tower.Hom.IsNatSq.of_cast_right _ (Tower.Hom.IsNatSq.of_cast_left _ hnat))
  rw [Tower.Hom.id_comp, Tower.Hom.comp_id] at hE
  have e₁ : ETrs.map hM hM' (a.comp (g.comp b')) =
      (ETrs.map hM (isClosedTower_CMshAux U hU _) a).comp
        ((ETrs.map _ (isClosedTower_CMshAux U' hU' _) g).comp (ETrs.map _ hM' b')) := by
    rw [ETrs.map_comp hM (isClosedTower_CMshAux U hU _) hM', ETrs.map_comp
      (isClosedTower_CMshAux U hU _) (isClosedTower_CMshAux U' hU' _) hM']
    rfl
  rw [← e₁] at hE
  have he := Tower.Hom.eq_of_eqv _ _ hE
  exact eq_of_heq ((ETrsGen.map_heq hM hM' _).trans ((heq_of_eq he).trans (cast_heq hty c)))

/-- **Weak faithfulness and fullness on mesh coarsenings of closed `n`-meshes** (DD Rmk 4.101):
over every coarsening of entrance path trusses the fibre of `ETrs` on mesh coarsenings is nonempty
and contractible. -/
theorem contractibleSpace_crsMshFib_nmesh (M M' : NMesh n) (hM : M.IsClosedTower)
    (hM' : M'.IsClosedTower)
    (c : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id) (hc : c.IsCoarsening) :
    (MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ c) := by
  obtain ⟨h, hh, he⟩ := exists_isCoarsening_etrs M M' hM hM' c hc
  have hne : (MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty :=
    ⟨⟨h.data, h, hh, rfl⟩, (MeshTower.etrsCrsMsh_eq _ _ _ h rfl).trans he⟩
  exact ⟨hne, MeshTower.contractibleSpace_crsMshFib hM hM' (M.hasCells hM)
    Function.bijective_id c hne⟩

variable (M M' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower)

/-- The endpoint-preserving coarsenings of the entrance path trusses of two closed `n`-meshes, as
a discrete space. -/
def CrsTrussHom : Type :=
  {c : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
    (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id //
      c.IsCoarsening ∧ c.IsEndPres}

instance : TopologicalSpace (CrsTrussHom M M' hM hM') := ⊥

instance : DiscreteTopology (CrsTrussHom M M' hM hM') := ⟨rfl⟩

/-- The entrance path truss functor on mesh coarsenings of closed `n`-meshes, into the discrete
space of truss coarsenings; continuous by DD Prop 4.82 (`isLocallyConstant_etrsCrsMsh`). -/
def etrsCrsMshMap :
    C(MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat), CrsTrussHom M M' hM hM') where
  toFun e := ⟨MeshTower.etrsCrsMsh _ _ e, MeshTower.etrsCrsMsh_isEPC _ _ (fun _ _ h ↦ h) e⟩
  continuous_toFun := by
    refine continuous_discrete_rng.2 fun b ↦ ?_
    convert (MeshTower.isLocallyConstant_etrsCrsMsh (M.hasEntrBundles_of_isClosedTower hM)
      (M'.hasEntrBundles_of_isClosedTower hM') (f := StratMap.id pointStrat)
      (fun _ _ h ↦ h)).isOpen_fiber b.1 using 1
    ext e
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

lemma etrsCrsMshMap_apply (e : MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) :
    (etrsCrsMshMap M M' hM hM' e).1 = MeshTower.etrsCrsMsh _ _ e := rfl

lemma preimage_etrsCrsMshMap (d : CrsTrussHom M M' hM hM') :
    etrsCrsMshMap M M' hM hM' ⁻¹' {d} =
      MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ d.1 := by
  ext e
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

/-- **The space of mesh coarsenings of closed `n`-meshes is homotopy equivalent, through `ETrs`,
to the discrete set of coarsenings of their entrance path trusses** (DD Cor 4.137, via Rmk 4.101
and Prop 4.82). -/
theorem etrsCrsMshMap_homotopyEquiv : ∃ g : C(CrsTrussHom M M' hM hM',
      MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)),
    (g.comp (etrsCrsMshMap M M' hM hM')).Homotopic (ContinuousMap.id _) ∧
      ((etrsCrsMshMap M M' hM hM').comp g).Homotopic (ContinuousMap.id _) :=
  exists_homotopyEquiv_of_fibres _ fun d ↦ by
    have := (contractibleSpace_crsMshFib_nmesh M M' hM hM' d.1 d.2.1).2
    exact (Homeomorph.setCongr (preimage_etrsCrsMshMap M M' hM hM' d)).contractibleSpace

/-- **The path components of the space of mesh coarsenings of closed `n`-meshes are the
coarsenings of their entrance path trusses** (DD Cor 4.137). -/
def zerothHomotopyCrsEquiv :
    ZerothHomotopy (MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) ≃
      CrsTrussHom M M' hM hM' :=
  zerothHomotopyEquivOfFibres (etrsCrsMshMap M M' hM hM')
    (fun d ↦ by
      obtain ⟨⟨e, he⟩, -⟩ := contractibleSpace_crsMshFib_nmesh M M' hM hM' d.1 d.2.1
      exact ⟨e, Subtype.ext he⟩)
    (fun a b hab ↦ by
      have hfib := (contractibleSpace_crsMshFib_nmesh M M' hM hM' _
        (etrsCrsMshMap M M' hM hM' b).2.1).2
      have ha : a ∈ MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _
          (etrsCrsMshMap M M' hM hM' b).1 := congrArg Subtype.val hab
      exact (PathConnectedSpace.joined (⟨a, ha⟩ : MeshTower.CrsMshFib _ _ _) ⟨b, rfl⟩).map
        continuous_subtypeVal)

@[simp] lemma zerothHomotopyCrsEquiv_mk
    (e : MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) :
    zerothHomotopyCrsEquiv M M' hM hM' (ZerothHomotopy.mk e) = etrsCrsMshMap M M' hM hM' e := rfl

include hM hM' in
/-- **All homotopy groups of the space of mesh coarsenings of closed `n`-meshes vanish**, at every
base point and in every positive dimension (DD Cor 4.137). -/
theorem subsingleton_homotopyGroup_crs (N : Type w) [Nonempty N]
    (e : MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) :
    Subsingleton (HomotopyGroup N (MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) e) := by
  have hx : e ∈ MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _
      (MeshTower.etrsCrsMsh (M.hasEntrBundles_of_isClosedTower hM)
        (M'.hasEntrBundles_of_isClosedTower hM') e) := rfl
  obtain ⟨K⟩ := MeshTower.nonempty_homotopyRel_crsMshFib hM hM' (M.hasCells hM)
    Function.bijective_id _ ⟨e, hx⟩
  have := subsingleton_homotopyGroup_of_homotopyRel K N
  exact subsingleton_homotopyGroup_of_subset (etrsCrsMshMap M M' hM hM').continuous hx
    (fun y hy ↦ congrArg Subtype.val hy) N

end NMesh

/-- The **space of framed subdivisions** of a closed `n`-mesh `M` by a closed `n`-mesh `M'` (DD
Term 4.135, for `M` a mesh cell): the space of mesh coarsenings `M' → M`. -/
abbrev NMesh.SubDiv {n : ℕ} (M' M : NMesh n) : Set (MeshTower.MapData M' M) :=
  MeshTower.CrsMshHomSp M' M (StratMap.id pointStrat)

/-- **Framed subdivisions are up to homotopy truss coarsenings** (DD Cor 4.137): for a closed
`n`-mesh `M'` and an `n`-mesh cell `M`, the map `ETrs` from the space of framed subdivisions
`SubDiv M' M` to the discrete set of coarsenings of entrance path trusses is a homotopy equivalence,
a bijection on path components, and all homotopy groups of positive dimension of `SubDiv M' M`
vanish. -/
def MeshSubdivWeakEquiv (n : ℕ) : Prop :=
  ∀ (M' M : NMesh n) (hM' : M'.IsClosedTower) (hM : M.IsClosedTower), NMesh.IsMeshCell M hM →
    (∃ g : C(NMesh.CrsTrussHom M' M hM' hM, NMesh.SubDiv M' M),
      (g.comp (NMesh.etrsCrsMshMap M' M hM' hM)).Homotopic (ContinuousMap.id _) ∧
        ((NMesh.etrsCrsMshMap M' M hM' hM).comp g).Homotopic (ContinuousMap.id _)) ∧
    (∃ E : ZerothHomotopy (NMesh.SubDiv M' M) ≃ NMesh.CrsTrussHom M' M hM' hM,
      ∀ e, E (ZerothHomotopy.mk e) = NMesh.etrsCrsMshMap M' M hM' hM e) ∧
    ∀ (N : Type) [Nonempty N] (e : NMesh.SubDiv M' M),
      Subsingleton (HomotopyGroup N (NMesh.SubDiv M' M) e)

/-- **DD Cor 4.137** (the cell hypothesis on the target is not needed). -/
theorem meshSubdivWeakEquiv (n : ℕ) : MeshSubdivWeakEquiv n := fun M' M hM' hM _ ↦
  ⟨NMesh.etrsCrsMshMap_homotopyEquiv M' M hM' hM,
    ⟨NMesh.zerothHomotopyCrsEquiv M' M hM' hM, fun _ ↦ rfl⟩,
    fun N _ e ↦ NMesh.subsingleton_homotopyGroup_crs M' M hM' hM N e⟩

/-- **Classifying framed subdivisions of framed regular cells** (DD Cor 4.71): every `n`-framed
regular cell is, up to isomorphism, the framed cell of an `n`-mesh cell `M` (DD Cor 4.129), and
for every closed `n`-mesh `M'` the path components of the space of framed subdivisions
`SubDiv M' M` are the truss coarsenings `ETrs M' → ETrs M` onto the truss of `M`, with all higher
homotopy groups trivial. -/
def MeshSubdivClassifying (n : ℕ) : Prop :=
  ∀ C : FrCell.{0} n, ∃ (M : NMesh n) (hM : M.IsClosedTower) (hc : NMesh.IsMeshCell M hM),
    Nonempty (NMesh.meshCell M hM hc ≅ C) ∧
    ∀ (M' : NMesh n) (hM' : M'.IsClosedTower),
      Nonempty (ZerothHomotopy (NMesh.SubDiv M' M) ≃ NMesh.CrsTrussHom M' M hM' hM) ∧
      ∀ (N : Type) [Nonempty N] (e : NMesh.SubDiv M' M),
        Subsingleton (HomotopyGroup N (NMesh.SubDiv M' M) e)

/-- **DD Cor 4.71.** -/
theorem meshSubdivClassifying (n : ℕ) : MeshSubdivClassifying n := fun C ↦ by
  obtain ⟨M, hM, hc, hi⟩ := NMesh.exists_meshCell_iso C
  exact ⟨M, hM, hc, hi, fun M' hM' ↦ ⟨⟨NMesh.zerothHomotopyCrsEquiv M' M hM' hM⟩,
    fun N _ e ↦ NMesh.subsingleton_homotopyGroup_crs M' M hM' hM N e⟩⟩

end FCT.Mesh
