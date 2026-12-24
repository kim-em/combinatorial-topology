module

public import FCT.Realization.TowerGlue
public import FCT.Realization.MeshSubdiv
public import FCT.Realization.TowerDuality

/-!
# Framed subdivisions of cell complexes up to homotopy

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Term 4.135 and Cor 4.137
(and Cor 4.71, Lemma 4.133), for cell meshes of combinatorially flat framed regular cell complexes.

* `cellSubDiv Y X` (DD Term 4.135): the space of framed subdivisions of `X` by `Y`, the space of
  mesh coarsenings `cellMsh Y → cellMsh X`. By `isFramedSubdivInj_iff` (DD Cor 4.134, corrected)
  the top components of these mesh coarsenings, read on the cellular models, are exactly the
  framed subdivisions `CStr Y → CStr X` with levelwise injective cellwise maps of meshes.
* `cellSubDivWeakEquiv` (DD Cor 4.137 for cell meshes): `ETrs` from `cellSubDiv Y X` to the
  discrete set of coarsenings of the entrance path trusses of the cell meshes is a homotopy
  equivalence and a bijection on path components, and all higher homotopy groups vanish. This is
  `meshSubdivWeakEquiv` for the closed meshes `cellMsh Y`, `cellMsh X`.
* `Bundle.HomOver.isCoarsening_conj_iff`, `isEndPres_conj_iff`,
  **`Tower.Hom.isCoarsening_conj_iff`** and **`Tower.Hom.isEndPres_conj_iff`**: transport of
  truss maps along isomorphisms (`Tower.Hom.conj`) preserves and reflects coarsenings and endpoint
  preservation (`Bundle.IsoOver.isSE_apply_iff`: isomorphisms preserve and reflect singular
  endpoints).
* `etrsGenCMshIso` (DD Obs 4.108 for `ETrsGen`), `CellCrsTrussHom Y X` (the endpoint-preserving
  coarsenings `𝔗 Y → 𝔗 X` of the truss towers `cellTower`), **`cellCrsTrussEquiv`**, `cellEtrsCrs`
  (`ETrs` read through `ETrs (cellMsh Y) ≅ 𝔗 Y`, `isNatSq_cellEtrsCrs`) and
  **`cellSubDivTrussWeakEquiv`**: DD Cor 4.137 with DD's target `𝔗 Y → 𝔗 X`. For `X` a framed
  regular cell this is DD Cor 4.71 for cell complexes.
* `CellFramedSubdiv Y X` and **`exists_cellSubDiv_equiv`**: the points of `cellSubDiv Y X` are, via
  their top components on the cellular models, exactly the framed subdivisions with levelwise
  injective cellwise maps (from `isFramedSubdivInj_iff`). With `MeshTower.Hom.Eqv.topMap_eq`,
  `MeshTower.Hom.Eqv.data_eq`, `CrsMap.ext_ordReal`.
* `FrCellComplex.flSubcell`, `IsFramedSubdivInjGen` (framed subdivisions by complexes that are not
  assumed flat), the named statement **`FramedSubdivFlat`** (DD Lemma 4.133, proved as
  `framedSubdivFlat` in `FCT.Realization.SubdivFramed`) and
  `framedSubdivInjCoarsening_of_framedSubdivFlat` (DD Cor 4.134 for arbitrary `Y`, given it; see
  `isFramedSubdivInjGen_iff_coarsening` in `FCT.Realization.SubdivFramed` for the unconditional
  statement).

**Narrowing.** The theorems above assume `Y` combinatorially flat, except
`framedSubdivInjCoarsening_of_framedSubdivFlat`, which assumes `FramedSubdivFlat`; by DD Lemma
4.133 (`framedSubdivFlat`) both assumptions hold for framed subdivisions.
-/

@[expose] public section

noncomputable section

open FCT.Geometry

namespace FCT.Mesh

variable {n : ℕ}

/-- **The space of framed subdivisions** of `X` by `Y` (DD Term 4.135): the space of mesh
coarsenings `cellMsh Y → cellMsh X`. -/
abbrev cellSubDiv (Y X : FlFrCellComplex.{0} n) : Set (MeshTower.MapData (cellMsh Y) (cellMsh X)) :=
  NMesh.SubDiv (cellMsh Y) (cellMsh X)

/-- **Framed subdivisions of cell complexes are up to homotopy truss coarsenings** (DD Cor 4.137
for cell meshes). -/
theorem cellSubDivWeakEquiv (Y X : FlFrCellComplex.{0} n) :
    (∃ g : C(NMesh.CrsTrussHom (cellMsh Y) (cellMsh X) (isClosedTower_cellMsh Y)
        (isClosedTower_cellMsh X), cellSubDiv Y X),
      (g.comp (NMesh.etrsCrsMshMap _ _ (isClosedTower_cellMsh Y)
        (isClosedTower_cellMsh X))).Homotopic (ContinuousMap.id _) ∧
      ((NMesh.etrsCrsMshMap _ _ (isClosedTower_cellMsh Y) (isClosedTower_cellMsh X)).comp
        g).Homotopic (ContinuousMap.id _)) ∧
    (∃ E : ZerothHomotopy (cellSubDiv Y X) ≃
        NMesh.CrsTrussHom (cellMsh Y) (cellMsh X) (isClosedTower_cellMsh Y)
          (isClosedTower_cellMsh X),
      ∀ e, E (ZerothHomotopy.mk e) =
        NMesh.etrsCrsMshMap _ _ (isClosedTower_cellMsh Y) (isClosedTower_cellMsh X) e) ∧
    ∀ (N : Type) [Nonempty N] (e : cellSubDiv Y X),
      Subsingleton (HomotopyGroup N (cellSubDiv Y X) e) :=
  ⟨NMesh.etrsCrsMshMap_homotopyEquiv _ _ _ _, ⟨NMesh.zerothHomotopyCrsEquiv _ _ _ _, fun _ => rfl⟩,
    fun N _ e => NMesh.subsingleton_homotopyGroup_crs _ _ (isClosedTower_cellMsh Y)
      (isClosedTower_cellMsh X) N e⟩

end FCT.Mesh

namespace FCT.Truss

universe u u'

namespace Bundle.IsoOver

variable {B E : Type u} [PartialOrder B] [PartialOrder E] {C D : Type u'} [PartialOrder C]
  [PartialOrder D] {p : Bundle B E} {q : Bundle C D} {β : B ≃o C}

/-- Isomorphisms of bundles send singular endpoints to singular endpoints. -/
lemma isSE_apply (i : p.IsoOver q β) {e : E} (h : p.IsSE e) : q.IsSE (i.toOrderIso e) := by
  have hb : q.proj (i.toOrderIso e) = β (p.proj e) := i.proj_apply e
  have hpre : ∀ y : {y : D // q.proj y = q.proj (i.toOrderIso e)},
      p.proj (i.toOrderIso.symm y.1) = p.proj e := fun y ↦ by
    have := i.symm.proj_apply y.1
    rw [symm_toOrderIso] at this
    rw [this, y.2, hb, OrderIso.symm_apply_apply]
  have key : ∀ y : {y : D // q.proj y = q.proj (i.toOrderIso e)},
      y = ⟨i.toOrderIso (⟨_, hpre y⟩ : {e' : E // p.proj e' = p.proj e}).1,
        by rw [i.proj_apply, hpre y, hb]⟩ :=
    fun y ↦ Subtype.ext (i.toOrderIso.apply_symm_apply y.1).symm
  have hfr := fun s t ↦ i.frame_iff' (b := p.proj e) (b' := q.proj (i.toOrderIso e)) hb s t
  refine ⟨?_, ?_⟩
  · rcases h.1 with h₁ | h₁
    · refine .inl fun y ↦ ?_
      rw [key y]
      exact (hfr ⟨e, rfl⟩ ⟨_, hpre y⟩).2 (h₁ _)
    · refine .inr fun y ↦ ?_
      rw [key y]
      exact (hfr ⟨_, hpre y⟩ ⟨e, rfl⟩).2 (h₁ _)
  · exact ((q.dim_eq_fibre _).trans (i.dim_eq e)).trans ((p.dim_eq_fibre _).symm.trans h.2)

/-- Isomorphisms of bundles preserve and reflect singular endpoints. -/
lemma isSE_apply_iff (i : p.IsoOver q β) (e : E) : q.IsSE (i.toOrderIso e) ↔ p.IsSE e := by
  refine ⟨fun h ↦ ?_, i.isSE_apply⟩
  have := i.symm.isSE_apply h
  rwa [symm_toOrderIso, OrderIso.symm_apply_apply] at this

end Bundle.IsoOver

namespace Bundle.HomOver

variable {B E B' E' : Type u} [PartialOrder B] [PartialOrder E] [PartialOrder B'] [PartialOrder E']
  {C D C' D' : Type u'} [PartialOrder C] [PartialOrder D] [PartialOrder C'] [PartialOrder D']
  {p : Bundle B E} {p' : Bundle B' E'} {q : Bundle C D} {q' : Bundle C' D'} {a : B →o B'}
  {β : B ≃o C} {β' : B' ≃o C'}

lemma conj_symm_conj (c : p.HomOver p' a) (i : p.IsoOver q β) (i' : p'.IsoOver q' β')
    (a' : C →o C') (ha : ∀ x, a' (β x) = β' (a x))
    (ha' : ∀ x, a (β.symm x) = β'.symm (a' x)) :
    (c.conj i i' a' ha).conj i.symm i'.symm a ha' = c :=
  HomOver.ext fun e ↦ by
    change i'.toOrderIso.symm (i'.toOrderIso (c.toFun (i.toOrderIso.symm
      (i.toOrderIso.symm.symm e)))) = c.toFun e
    rw [OrderIso.symm_apply_apply, OrderIso.symm_symm, OrderIso.symm_apply_apply]

/-- Transport along isomorphisms preserves coarsenings. -/
lemma IsCoarsening.conj {c : p.HomOver p' a} (hc : c.IsCoarsening) (i : p.IsoOver q β)
    (i' : p'.IsoOver q' β') (a' : C →o C') (ha : ∀ x, a' (β x) = β' (a x)) :
    (c.conj i i' a' ha).IsCoarsening := by
  obtain ⟨hr, hs⟩ := (isCoarsening_iff' c).1 hc
  refine (isCoarsening_iff' _).2 ⟨fun e he ↦ ?_, fun x y hy ↦ ?_⟩
  · rw [conj_toFun, i'.dim_eq]
    refine hr _ ?_
    rw [← i.dim_eq, OrderIso.apply_symm_apply]
    exact he
  · have hy' : p'.proj (i'.toOrderIso.symm y) = a (β.symm x) := by
      have := i'.symm.proj_apply y
      rw [IsoOver.symm_toOrderIso] at this
      rw [this, hy, eq_comm, OrderIso.eq_symm_apply, ← ha, OrderIso.apply_symm_apply]
    obtain ⟨e₀, he₀, hce⟩ := hs (β.symm x) _ hy'
    refine ⟨i.toOrderIso e₀, ?_, ?_⟩
    · rw [i.proj_apply, he₀, OrderIso.apply_symm_apply]
    · rw [conj_toFun, OrderIso.symm_apply_apply, hce, OrderIso.apply_symm_apply]

/-- **Transport along isomorphisms preserves and reflects coarsenings.** -/
theorem isCoarsening_conj_iff (c : p.HomOver p' a) (i : p.IsoOver q β) (i' : p'.IsoOver q' β')
    (a' : C →o C') (ha : ∀ x, a' (β x) = β' (a x)) :
    (c.conj i i' a' ha).IsCoarsening ↔ c.IsCoarsening := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj i i' a' ha⟩
  have ha' : ∀ x, a (β.symm x) = β'.symm (a' x) := fun x ↦ by
    rw [OrderIso.eq_symm_apply, ← ha, OrderIso.apply_symm_apply]
  rw [← c.conj_symm_conj i i' a' ha ha']
  exact h.conj i.symm i'.symm a ha'

/-- Transport along isomorphisms preserves endpoint preservation. -/
lemma IsEndPres.conj {c : p.HomOver p' a} (hc : c.IsEndPres) (i : p.IsoOver q β)
    (i' : p'.IsoOver q' β') (a' : C →o C') (ha : ∀ x, a' (β x) = β' (a x)) :
    (c.conj i i' a' ha).IsEndPres := by
  refine (isEndPres_iff _).2 fun e he ↦ ?_
  rw [conj_toFun, i'.dim_eq]
  refine (isEndPres_iff c).1 hc _ ?_
  rw [← i.isSE_apply_iff, OrderIso.apply_symm_apply]
  exact he

/-- **Transport along isomorphisms preserves and reflects endpoint preservation.** -/
theorem isEndPres_conj_iff (c : p.HomOver p' a) (i : p.IsoOver q β) (i' : p'.IsoOver q' β')
    (a' : C →o C') (ha : ∀ x, a' (β x) = β' (a x)) :
    (c.conj i i' a' ha).IsEndPres ↔ c.IsEndPres := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj i i' a' ha⟩
  have ha' : ∀ x, a (β.symm x) = β'.symm (a' x) := fun x ↦ by
    rw [OrderIso.eq_symm_apply, ← ha, OrderIso.apply_symm_apply]
  rw [← c.conj_symm_conj i i' a' ha ha']
  exact h.conj i.symm i'.symm a ha'

end Bundle.HomOver

namespace Tower

/-- **Transport along isomorphisms preserves and reflects coarsenings of towers.** -/
theorem Hom.isCoarsening_conj_iff : {n : ℕ} → {B B' : PartOrd.{u}} → {C C' : PartOrd.{u'}} →
    {T : Tower n B} → {T' : Tower n B'} → {S : Tower n C} → {S' : Tower n C'} → {a : B →o B'} →
    {β : B ≃o C} → {β' : B' ≃o C'} → (h : T.Hom T' a) → (I : Tower.Iso T S β) →
    (I' : Tower.Iso T' S' β') → (a' : C →o C') → (ha : ∀ x, a' (β x) = β' (a x)) →
    (h.conj I I' a' ha).IsCoarsening ↔ h.IsCoarsening
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | _ + 1, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _, ⟨c, h⟩, ⟨i, I⟩,
    ⟨i', I'⟩, a', ha =>
    and_congr (c.isCoarsening_conj_iff i i' a' ha) (Hom.isCoarsening_conj_iff h I I' _ _)

/-- **Transport along isomorphisms preserves and reflects endpoint preservation of towers.** -/
theorem Hom.isEndPres_conj_iff : {n : ℕ} → {B B' : PartOrd.{u}} → {C C' : PartOrd.{u'}} →
    {T : Tower n B} → {T' : Tower n B'} → {S : Tower n C} → {S' : Tower n C'} → {a : B →o B'} →
    {β : B ≃o C} → {β' : B' ≃o C'} → (h : T.Hom T' a) → (I : Tower.Iso T S β) →
    (I' : Tower.Iso T' S' β') → (a' : C →o C') → (ha : ∀ x, a' (β x) = β' (a x)) →
    (h.conj I I' a' ha).IsEndPres ↔ h.IsEndPres
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | _ + 1, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _, ⟨c, h⟩, ⟨i, I⟩,
    ⟨i', I'⟩, a', ha =>
    and_congr (c.isEndPres_conj_iff i i' a' ha) (Hom.isEndPres_conj_iff h I I' _ _)

end Tower

end FCT.Truss

namespace FCT.Mesh

open FCT.Geometry FCT.Truss

variable {n : ℕ}

/-- `ETrs (CMsh T) ≅ T` (DD Obs 4.108, `etrsCMshIso`), stated for `ETrsGen`, the entrance path
truss used by the hom-space results. -/
def etrsGenCMshIso (T : Truss.Tower n (PartOrd.of PUnit.{1})) (hT : T.IsClosed) :
    Tower.Iso (ETrsGen (CMsh T hT) ((CMsh T hT).hasEntrBundles_of_isClosedTower
      (isClosedTower_CMsh T hT))) T pointModel.{0, 0, 0}.fposIso :=
  cast (by rw [eTrsGen_eq_eTrs]) (etrsCMshIso T hT)

/-- The **endpoint-preserving coarsenings of the trusses** `𝔗 Y → 𝔗 X` of two combinatorially
flat framed regular cell complexes, as a discrete space: maps of the truss towers `cellTower`
over the point that are coarsenings and endpoint-preserving on every level. -/
def CellCrsTrussHom (Y X : FlFrCellComplex.{0} n) : Type :=
  {c : (cellTower Y).Hom (cellTower X) OrderHom.id // c.IsCoarsening ∧ c.IsEndPres}

instance (Y X : FlFrCellComplex.{0} n) : TopologicalSpace (CellCrsTrussHom Y X) := ⊥

instance (Y X : FlFrCellComplex.{0} n) : DiscreteTopology (CellCrsTrussHom Y X) := ⟨rfl⟩

/-- **Coarsenings of entrance path trusses of cell meshes are coarsenings of the trusses of the
complexes**: transport along `ETrs (cellMsh Y) ≅ 𝔗 Y` and `ETrs (cellMsh X) ≅ 𝔗 X`
(`Tower.Hom.conjEquiv`), which preserves and reflects coarsenings and endpoint preservation. -/
def cellCrsTrussEquiv (Y X : FlFrCellComplex.{0} n) :
    NMesh.CrsTrussHom (cellMsh Y) (cellMsh X) (isClosedTower_cellMsh Y)
      (isClosedTower_cellMsh X) ≃ CellCrsTrussHom Y X :=
  (Tower.Hom.conjEquiv (etrsGenCMshIso _ (isClosed_cellTower Y))
    (etrsGenCMshIso _ (isClosed_cellTower X)) OrderHom.id OrderHom.id
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)).subtypeEquiv fun c ↦
    and_congr (Tower.Hom.isCoarsening_conj_iff c _ _ _ _).symm
      (Tower.Hom.isEndPres_conj_iff c _ _ _ _).symm

lemma cellCrsTrussEquiv_apply (Y X : FlFrCellComplex.{0} n)
    (c : NMesh.CrsTrussHom (cellMsh Y) (cellMsh X) (isClosedTower_cellMsh Y)
      (isClosedTower_cellMsh X)) :
    (cellCrsTrussEquiv Y X c).1 = c.1.conj (etrsGenCMshIso _ (isClosed_cellTower Y))
      (etrsGenCMshIso _ (isClosed_cellTower X)) OrderHom.id (fun _ ↦ Subsingleton.elim _ _) :=
  rfl

/-- The entrance path truss functor on framed subdivisions of cell complexes, with values in the
coarsenings of the trusses `𝔗 Y → 𝔗 X`: `ETrs` followed by `cellCrsTrussEquiv`. -/
def cellEtrsCrs (Y X : FlFrCellComplex.{0} n) : C(cellSubDiv Y X, CellCrsTrussHom Y X) :=
  (⟨cellCrsTrussEquiv Y X, continuous_of_discreteTopology⟩ :
    C(NMesh.CrsTrussHom (cellMsh Y) (cellMsh X) (isClosedTower_cellMsh Y)
      (isClosedTower_cellMsh X), CellCrsTrussHom Y X)).comp
    (NMesh.etrsCrsMshMap _ _ (isClosedTower_cellMsh Y) (isClosedTower_cellMsh X))

/-- **`cellEtrsCrs e` is `ETrs e` read through `ETrs (cellMsh) ≅ 𝔗`**: the square formed by
`ETrs e`, `cellEtrsCrs e` and the isomorphisms `etrsGenCMshIso` commutes. -/
theorem isNatSq_cellEtrsCrs (Y X : FlFrCellComplex.{0} n) (e : cellSubDiv Y X) :
    Tower.Hom.IsNatSq (MeshTower.etrsCrsMsh _ _ e) (etrsGenCMshIso _ (isClosed_cellTower Y))
      (etrsGenCMshIso _ (isClosed_cellTower X)) (cellEtrsCrs Y X e).1 :=
  Tower.Hom.isNatSq_conj _ _ _ _ _

/-- **Framed subdivisions of cell complexes are up to homotopy truss coarsenings** (DD Cor 4.137):
for combinatorially flat framed regular cell complexes `Y`, `X`, the map `cellEtrsCrs` from the
space of framed subdivisions `cellSubDiv Y X` to the discrete set of endpoint-preserving
coarsenings `𝔗 Y → 𝔗 X` is a homotopy equivalence and a bijection on path components, and all
homotopy groups of positive dimension of `cellSubDiv Y X` vanish. -/
theorem cellSubDivTrussWeakEquiv (Y X : FlFrCellComplex.{0} n) :
    (∃ g : C(CellCrsTrussHom Y X, cellSubDiv Y X),
      (g.comp (cellEtrsCrs Y X)).Homotopic (ContinuousMap.id _) ∧
      ((cellEtrsCrs Y X).comp g).Homotopic (ContinuousMap.id _)) ∧
    (∃ E : ZerothHomotopy (cellSubDiv Y X) ≃ CellCrsTrussHom Y X,
      ∀ e, E (ZerothHomotopy.mk e) = cellEtrsCrs Y X e) ∧
    ∀ (N : Type) [Nonempty N] (e : cellSubDiv Y X),
      Subsingleton (HomotopyGroup N (cellSubDiv Y X) e) := by
  obtain ⟨⟨g, hg₁, hg₂⟩, ⟨E, hE⟩, hπ⟩ := cellSubDivWeakEquiv Y X
  set φ := NMesh.etrsCrsMshMap _ _ (isClosedTower_cellMsh Y) (isClosedTower_cellMsh X)
  set Q := cellCrsTrussEquiv Y X
  have hφg : ∀ c, φ (g c) = c := fun c ↦
    congrArg (fun f : C(_, _) ↦ f c) (NMesh.eq_of_homotopic_discrete hg₂)
  let q' : C(CellCrsTrussHom Y X, NMesh.CrsTrussHom (cellMsh Y) (cellMsh X)
      (isClosedTower_cellMsh Y) (isClosedTower_cellMsh X)) :=
    ⟨Q.symm, continuous_of_discreteTopology⟩
  have h₁ : (g.comp q').comp (cellEtrsCrs Y X) = g.comp φ := by
    refine ContinuousMap.ext fun e ↦ ?_
    change g (Q.symm (Q (φ e))) = g (φ e)
    rw [Equiv.symm_apply_apply]
  have h₂ : (cellEtrsCrs Y X).comp (g.comp q') = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun c ↦ ?_
    change Q (φ (g (Q.symm c))) = c
    rw [hφg, Equiv.apply_symm_apply]
  refine ⟨⟨g.comp q', h₁ ▸ hg₁, h₂ ▸ ContinuousMap.Homotopic.refl _⟩,
    ⟨E.trans Q, fun e ↦ ?_⟩, hπ⟩
  change Q (E _) = Q (φ e)
  rw [hE]

end FCT.Mesh

namespace FCT.Mesh

open FCT.Geometry FCT.Truss

variable {n : ℕ}

/-- **The closed subcell of `y`** of any framed regular cell complex, as a combinatorially flat
complex: closed cells of framed regular cell complexes are flat by definition
(`FrCellComplex.subcell_isCombFlat`), so the complex itself need not be. -/
def _root_.FCT.Geometry.FrCellComplex.flSubcell (C : FrCellComplex.{0} n) (y : C.X) :
    FlFrCellComplex.{0} n :=
  ⟨C.subcell y, C.subcell_isCombFlat y⟩

open Classical in
/-- **Framed subdivisions by arbitrary framed regular cell complexes** (DD Defn 4.131, with
levelwise injective cellwise maps as in `IsFramedSubdivInj`): `Y` need not be combinatorially
flat, since only the cell meshes of its closed cells `Y^{≥ y}` are used. -/
def IsFramedSubdivInjGen (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X)) : Prop :=
  ∀ y : Y.X, ∃ h : (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat),
    h.IsLevelInj ∧
      ∀ p, (cellModel X).φ (h.topMap.toFun p) =
        (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)

/-- For combinatorially flat `Y` this is `IsFramedSubdivInj`. -/
theorem isFramedSubdivInjGen_iff (Y X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.obj.X → Y.obj.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X)) :
    IsFramedSubdivInjGen Y.obj X F ↔ IsFramedSubdivInj Y X F :=
  Iff.rfl

/-- **Framed subdivisions are flat** (DD Lemma 4.133), as a statement: a framed regular cell
complex `Y` that admits a framed subdivision (with levelwise injective cellwise maps) of an
`n`-framed regular cell `X` is combinatorially flat. Proved as `framedSubdivFlat`
(FCT/Realization/SubdivFramed.lean), following DD's outline: the `n`-mesh structure on `CStr Y` is
built level by level, refining the cell projections of `X` along `F`; see
`framedSubdivInjCoarsening_of_framedSubdivFlat` for what it gives. -/
def FramedSubdivFlat (n : ℕ) : Prop :=
  ∀ (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n), X.obj.IsCell →
    ∀ F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X),
    IsFramedSubdivInjGen Y X F → Y.IsCombFlat

open Classical in
/-- **DD Cor 4.134 for arbitrary `Y`, given DD Lemma 4.133**: if `FramedSubdivFlat n` holds, a
framed subdivision (levelwise injective cellwise maps) of an `n`-framed regular cell `X` by any
framed regular cell complex `Y` makes `Y` flat, and is then, on the cellular models, the top
component of a mesh coarsening `cellMsh Y → cellMsh X`. -/
theorem framedSubdivInjCoarsening_of_framedSubdivFlat (hfl : FramedSubdivFlat n)
    (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n) (hX : X.obj.IsCell)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X)) (hF : IsFramedSubdivInjGen Y X F) :
    ∃ hY : Y.IsCombFlat,
      ∃ h : (cellMsh ⟨Y, hY⟩).Hom (cellMsh X) (StratMap.id pointStrat), h.IsCoarsening ∧
        ∀ p, (cellModel X).φ (h.topMap.toFun p) =
          F.toHomeomorph ((cellModel (⟨Y, hY⟩ : FlFrCellComplex.{0} n)).φ p) :=
  ⟨hfl Y X hX F hF, framedSubdivInjCoarsening ⟨Y, hfl Y X hX F hF⟩ X F hF⟩

end FCT.Mesh

namespace FCT.Mesh

open FCT.Geometry FCT.Truss

universe u v

/-- Equivalent maps of mesh towers over base maps with the same underlying function have the same
top components. -/
theorem MeshTower.Hom.Eqv.topMap_eq : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} →
    (h : T.Hom T' f) → (k : T.Hom T' g) → (∀ b, f.toFun b = g.toFun b) → h.Eqv k →
    ∀ p, h.topMap.toFun p = k.topMap.toFun p
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfg, _ => hfg
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, h⟩, ⟨_, k⟩, _, ⟨e, a⟩ =>
    MeshTower.Hom.Eqv.topMap_eq h k e a

/-- Equivalent maps of mesh towers have the same data. -/
theorem MeshTower.Hom.Eqv.data_eq : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} →
    (h : T.Hom T' f) → (k : T.Hom T' g) → h.Eqv k → h.data = k.data
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, h⟩, ⟨_, k⟩, ⟨e, a⟩ =>
    Prod.ext (ContinuousMap.ext e) (MeshTower.Hom.Eqv.data_eq h k a)

/-- Subdivisions of classifying stratifications are determined by their homeomorphisms. -/
theorem CrsMap.ext_ordReal {P Q : Type} [PartialOrder P] [PartialOrder Q]
    {F G : CrsMap (OrdReal.leastVertex : OrdReal P → P) (OrdReal.leastVertex : OrdReal Q → Q)}
    (h : ∀ z, F.toHomeomorph z = G.toHomeomorph z) : F = G := by
  obtain ⟨F, l, hl⟩ := F
  obtain ⟨G, l', hl'⟩ := G
  obtain rfl : F = G := Homeomorph.ext h
  obtain rfl : l = l' := funext fun y ↦ by
    have h₁ := hl (AbstractSimplicialComplex.vertex _ y)
    have h₂ := hl' (AbstractSimplicialComplex.vertex _ y)
    rw [Bundle.leastVertex_vertex] at h₁ h₂
    exact h₁.symm.trans h₂
  rfl

variable {n : ℕ}

open Classical in
/-- The **framed subdivisions** `CStr Y → CStr X` with levelwise injective cellwise maps
(`IsFramedSubdivInj`), as a set. -/
def CellFramedSubdiv (Y X : FlFrCellComplex.{0} n) : Type :=
  {F : CrsMap (OrdReal.leastVertex : OrdReal Y.obj.X → Y.obj.X)
    (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X) // IsFramedSubdivInj Y X F}

open Classical in
/-- **The points of the space of framed subdivisions are the framed subdivisions** (DD Term 4.135
with DD Cor 4.134, corrected): reading the top component of a mesh coarsening
`cellMsh Y → cellMsh X` on the cellular models is a bijection from `cellSubDiv Y X` onto the
framed subdivisions `CStr Y → CStr X` with levelwise injective cellwise maps. -/
theorem exists_cellSubDiv_equiv (Y X : FlFrCellComplex.{0} n) :
    ∃ E : cellSubDiv Y X ≃ CellFramedSubdiv Y X,
      ∀ (e : cellSubDiv Y X) (h : (cellMsh Y).Hom (cellMsh X) (StratMap.id pointStrat)),
        h.data = e.1 → ∀ p, (cellModel X).φ (h.topMap.toFun p) =
          (E e).1.toHomeomorph ((cellModel Y).φ p) := by
  have hsurj := MeshTower.projSurj_of_isClosedTower _ (isClosedTower_cellMsh Y)
  -- the framed subdivision of a point, through a chosen presenting coarsening
  have key : ∀ e : cellSubDiv Y X, ∃ F : CellFramedSubdiv Y X,
      ∀ h : (cellMsh Y).Hom (cellMsh X) (StratMap.id pointStrat), h.data = e.1 →
        ∀ p, (cellModel X).φ (h.topMap.toFun p) = F.1.toHomeomorph ((cellModel Y).φ p) := by
    rintro ⟨e, h₀, hc, rfl⟩
    obtain ⟨F, hF, -⟩ := isFramedSubdiv_of_isCoarsening h₀ hc
    have htop : ∀ p, (cellModel X).φ (h₀.topMap.toFun p) = F.toHomeomorph ((cellModel Y).φ p) :=
      fun p ↦ by rw [hF, Homeomorph.symm_apply_apply]
    refine ⟨⟨F, (isFramedSubdivInj_iff Y X F).2 ⟨h₀, hc, htop⟩⟩, fun h hd p ↦ ?_⟩
    rw [MeshTower.Hom.Eqv.topMap_eq h h₀ (fun _ ↦ rfl) (MeshTower.Hom.eqv_of_data_eq h h₀ hd) p,
      htop]
  choose Φ hΦ using key
  have hinj : Function.Injective Φ := by
    rintro ⟨e, h, hc, rfl⟩ ⟨e', h', hc', rfl⟩ hee
    have ht : ∀ p, h.topMap.toFun p = h'.topMap.toFun p := fun p ↦ (cellModel X).φ.injective (by
      rw [hΦ ⟨_, h, hc, rfl⟩ h rfl, hΦ ⟨_, h', hc', rfl⟩ h' rfl, hee])
    exact Subtype.ext (MeshTower.Hom.Eqv.data_eq h h'
      (MeshTower.Hom.eqv_of_topMap_eq hsurj h h' ht).2)
  have hsurj' : Function.Surjective Φ := by
    rintro ⟨F, hF⟩
    obtain ⟨h, hc, htop⟩ := framedSubdivInjCoarsening Y X F hF
    refine ⟨⟨h.data, h, hc, rfl⟩, Subtype.ext (CrsMap.ext_ordReal fun z ↦ ?_)⟩
    obtain ⟨p, rfl⟩ := (cellModel Y).φ.surjective z
    exact (hΦ ⟨h.data, h, hc, rfl⟩ h rfl p).symm.trans (htop p)
  exact ⟨Equiv.ofBijective Φ ⟨hinj, hsurj'⟩, hΦ⟩

end FCT.Mesh
