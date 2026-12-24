module

public import FCT.Realization.SubdivTop

/-!
# DD Lemma 4.133: framed subdivisions are flat

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Lemma 4.133 (framed
subdivisions are flat) and Cor 4.134 (framed subdivisions are mesh coarsenings) for arbitrary
framed regular cell complexes `Y`. `FCT.Realization.SubdivTower` builds the refined tower
`subdivTower` of a framed subdivision `F : CStr Y → CStr X` with levelwise injective cellwise maps,
and `FCT.Realization.SubdivTop` identifies the cellular poset of its mesh complex with that of `Y`
(`subdivCplxIso`). This file shows that the identification carries the framing of `Y` to that of
the mesh complex, which is combinatorially flat.

* `MeshFamily.isSing_tot_pullback_iff`, `MeshFamily.Hom.IsSingular.toPullback`,
  `MeshFamily.isSingular_toRefineHom`, `MeshTower.Hom.IsSingular.toPullback`,
  **`MeshTower.isSingular_refineHom`** and **`isSingular_subdivHom`**: the maps of the pieces into
  the refined tower are singular (the image cuts of the pieces are refined cuts).
* **`etrsGenCMshAuxIso`** (DD Obs 4.108 for `ETrsGen`), **`etrsGenCMshAuxIso_top`** (on top
  posets it is the cell map of the top cellular model), `etrsGenCMshAuxIso_top_symm` and
  `cellEtrsGenIso`.
* **`subdivCellHom`**: the cellwise maps on entrance path trusses, as final-vector maps
  `Y^{≥ y} → meshCplx (subdivTower)`; **`subdivCplxIso_subdivCellHom`**: through `subdivCplxIso`
  they are the cell inclusions.
* **`isCombFlat_of_subdivHom`** and **`framedSubdivFlat`**: DD Lemma 4.133 (`FramedSubdivFlat n`
  for all `n`). The proof compares framings cell by cell
  (`FrCellComplex.isSimplex_comp_iff_of_isFinalVecMap`) and concludes by
  `IsCombFlat.of_equiv`.
* **`isFramedSubdivInjGen_iff_coarsening`**: DD Cor 4.134 (corrected as in
  `isFramedSubdivInj_iff`) for arbitrary `Y`.

**Narrowing.** As in `IsFramedSubdivInjGen`, the cellwise maps of meshes are levelwise injective.
`X` need not be a cell.
-/

@[expose] public section

noncomputable section

open Set FCT.Geometry

universe u v w

namespace FCT.Mesh

attribute [local instance] MeshTower.ImgPiece.top₀

namespace MeshFamily

section ToPullback

variable {B₀ : Type u} [TopologicalSpace B₀] {S₀ : Type v} {σ₀ : B₀ → S₀}
  {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B'' : Type u} [TopologicalSpace B''] {S'' : Type v} {σ'' : B'' → S''}
  {F₀ : MeshFamily σ₀} {F : MeshFamily σ} {β : StratMap σ₀ σ}

/-- A point of a pullback lies on a singular sheet exactly when its image does. -/
lemma isSing_tot_pullback_iff {G : B'' → B} {hG : Continuous G} {g : S'' → S}
    {hσ : ∀ b, σ (G b) = g (σ'' b)} (z : (F.pullback hG hσ).total) :
    (F.pullback hG hσ).IsSing ((F.pullback hG hσ).tot z) ↔ F.IsSing (F.tot (pullbackMap z)) := by
  rw [tot_pullbackMap]
  exact Iff.rfl

/-- Maps into pullbacks keep singularity. -/
lemma Hom.IsSingular.toPullback {c : Hom F₀ F β} (hc : c.IsSingular) {G : B'' → B}
    (hG : Continuous G) {g : S'' → S} (hσ : ∀ b, σ (G b) = g (σ'' b)) (β'' : StratMap σ₀ σ'')
    (hβ : ∀ x, G (β''.toFun x) = β.toFun x) : (c.toPullback hG hσ β'' hβ).IsSingular := by
  intro z hz
  rw [isSing_tot_pullback_iff, Hom.pullbackMap_toPullback]
  exact hc z hz

end ToPullback

variable {ι : Type w} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F' : MeshFamily σ'} {B : ι → Type u} [∀ i, TopologicalSpace (B i)] {S : ι → Type v}
  {σ : ∀ i, B i → S i} {F : ∀ i, MeshFamily (σ i)} {β : ∀ i, StratMap (σ i) σ'}
  (c : ∀ i, Hom (F i) F' (β i))
  [Finite ι] [∀ i, CompactSpace (B i)] [T2Space B'] {R : Type v} {ρ : B' → R}
  (hF' : F'.IsClosedBundle) (hF : ∀ i, (F i).IsClosedBundle)
  (hβ : ∀ i, Function.Injective (β i).toFun) (hc : ∀ i, Function.Injective (c i).toFun)
  (hρ : ∀ i v b', ρ b' = ρ ((β i).toFun v) → ∃ v', σ i v' = σ i v ∧ (β i).toFun v' = b')
  (hT : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot))
  (hρ' : ∀ i v v', σ i v = σ i v' → ρ ((β i).toFun v) = ρ ((β i).toFun v'))
  (hpc : ∀ r, IsPreconnected (ρ ⁻¹' {r}))

/-- **The pieces map singular strata to refined singular strata**: the image of a cut of a piece
is a refined cut. -/
theorem isSingular_toRefineHom (i : ι) (β' : StratMap (σ i) ρ)
    (hβ' : ∀ v, β'.toFun v = (β i).toFun v) :
    (toRefineHom c hF' hF hβ hc hρ hT hρ' hpc i β' hβ').IsSingular := by
  intro x hx
  obtain ⟨j, hj, hjy⟩ := exists_sortedAt_eq (mem_C_refineData c hF' hF hβ hc hρ hT hx)
  refine ⟨j, ?_, ?_⟩
  · change j < (refineData c hF' hF hβ hc hρ hT).ncut (ρ ((c i).toFun x).1.1)
    rw [ClosedCutData.ncut_eq]
    exact hj
  · change (refineData c hF' hF hβ hc hρ hT).toFamily.height ((c i).toFun x).1.1
      ((c i).toFun x).1.2 = 2 * j + 1
    rw [← hjy]
    exact ClosedCutData.height_sortedAt _ hj

end MeshFamily

namespace MeshTower

/-- Maps into pullbacks keep singularity. -/
theorem Hom.IsSingular.toPullback : {n : ℕ} → {B₀ : Type u} → [TopologicalSpace B₀] →
    {S₀ : Type v} → {σ₀ : B₀ → S₀} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B'' : Type u} → [TopologicalSpace B''] → {S'' : Type v} → {σ'' : B'' → S''} →
    {T₀ : MeshTower n σ₀} → {T : MeshTower n σ} → {β : StratMap σ₀ σ} → (h : T₀.Hom T β) →
    h.IsSingular → (G : B'' → B) → (hG : Continuous G) → (g : S'' → S) →
    (hσ : ∀ b, σ (G b) = g (σ'' b)) → (β'' : StratMap σ₀ σ'') →
    (hβ : ∀ x, G (β''.toFun x) = β.toFun x) → (h.toPullback G hG g hσ β'' hβ).IsSingular
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, S'', _, _, _, _, h, hs, _, hG, g, hσ, β'', hβ =>
    ⟨MeshFamily.Hom.IsSingular.toPullback hs.1 hG hσ β'' hβ,
      Hom.IsSingular.toPullback h.2 hs.2 _ MeshFamily.continuous_pullbackMap
        (fun t : S'' × ℕ => (g t.1, t.2)) MeshFamily.tot_pullbackMap _
        (MeshFamily.Hom.pullbackMap_toPullback h.1 hG hσ β'' hβ)⟩

/-- **The maps of the pieces into the refined tower are singular.** -/
theorem isSingular_refineHom {ι : Type w} [Finite ι] : {n : ℕ} → {B' : Type u} →
    [TopologicalSpace B'] → [T2Space B'] → {S' : Type v} → {σ' : B' → S'} →
    (T' : MeshTower n σ') → (hT' : T'.IsClosedTower) → (P : ι → ImgPiece T') →
    (hP : ∀ i, (P i).IsGood) → (hLP : ImgPiece.LevelPartition P) → {R : Type v} → (ρ : B' → R) →
    (hρ : ∀ i v b', ρ b' = ρ ((P i).β.toFun v) →
      ∃ v', (P i).σ₀ v' = (P i).σ₀ v ∧ (P i).β.toFun v' = b') →
    (hρ' : ∀ i v v', (P i).σ₀ v = (P i).σ₀ v' → ρ ((P i).β.toFun v) = ρ ((P i).β.toFun v')) →
    (hpc : ∀ r, IsPreconnected (ρ ⁻¹' {r})) →
    (hpc₀ : ∀ i s, IsPreconnected ((P i).σ₀ ⁻¹' {s})) → (i : ι) →
    (β' : StratMap (P i).σ₀ ρ) → (hβ' : ∀ v, β'.toFun v = (P i).β.toFun v) →
    (refineHom T' hT' P hP hLP ρ hρ hρ' hpc hpc₀ i β' hβ').IsSingular
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, T', hT', P, hP, hLP, _, _, hρ, hρ', hpc, hpc₀, i, β', hβ' => by
    have : ∀ i, CompactSpace (P i).B₀ := fun i => (hP i).compact
    exact ⟨MeshFamily.isSingular_toRefineHom (fun i => (P i).b.1) hT'.1
      (fun i => (hP i).closed.1) (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base
      hρ' hpc i β' hβ',
      Hom.IsSingular.toPullback _ (isSingular_refineHom T'.2 hT'.2 _ _ hLP.2 _ _ _ _ _ i _ _)
        _ _ _ _ _ _⟩

end MeshTower

/-! ### The entrance path truss of a classifying mesh, on top posets -/

/-- **`ETrsGen (CMsh T) ≅ T`** (DD Obs 4.108) over a cellular model of the base, for the entrance
path truss `ETrsGen`: the stages are those of `etrsCMshAuxIso`. -/
def etrsGenCMshAuxIso : {n : ℕ} → {B : PartOrd.{w}} → [Fintype B] → [DecidableEq B] →
    (T : Truss.Tower n B) → (hT : T.IsClosed) → {X : Type u} → [TopologicalSpace X] →
    {S : Type w} → {τ : X → S} → (M : CellModel τ B) → [Fact (IsEntrAntisymm τ)] →
    Truss.Tower.Iso (ETrsGen (CMshAux T hT M) ((CMshAux T hT M).hasEntrBundles_of_isClosedTower
      (isClosedTower_CMshAux T hT M))) T M.fposIso
  | 0, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, ⟨E, p, t⟩, ⟨hc, ht⟩, _, _, _, _, M, _ =>
    letI := p.fintypeTotal
    letI : DecidableEq E := Classical.decEq _
    ⟨MeshFamily.realIsoOver p hc M, etrsGenCMshAuxIso t ht (MeshFamily.realCellModel p hc M)⟩

/-- **On top posets, `etrsGenCMshAuxIso` is the cell map of the top cellular model**: read
through `MeshTower.topIso`, it sends a top stratum to its cell. -/
theorem etrsGenCMshAuxIso_top : {n : ℕ} → {B : PartOrd.{w}} → [Fintype B] → [DecidableEq B] →
    (T : Truss.Tower n B) → (hT : T.IsClosed) → {X : Type u} → [TopologicalSpace X] →
    {S : Type w} → {τ : X → S} → (M : CellModel τ B) → [Fact (IsEntrAntisymm τ)] →
    [Fact (IsEntrAntisymm (CMshAux T hT M).topStrat)] →
    (e : (ETrsGen (CMshAux T hT M) ((CMshAux T hT M).hasEntrBundles_of_isClosedTower
      (isClosedTower_CMshAux T hT M))).top) →
    (etrsGenCMshAuxIso T hT M).top e = (CMshAux.topModel T hT M).fposIso
      (MeshTower.topIso _ _ e)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, ⟨E, p, t⟩, ⟨hc, ht⟩, _, _, _, _, M, _, _, e =>
    letI := p.fintypeTotal
    letI : DecidableEq E := Classical.decEq _
    etrsGenCMshAuxIso_top t ht (MeshFamily.realCellModel p hc M) e

/-- The top stratum sent by `etrsGenCMshAuxIso` to a cell is the stratum of the cell. -/
theorem etrsGenCMshAuxIso_top_symm {n : ℕ} {B : PartOrd.{w}} [Fintype B] [DecidableEq B]
    (T : Truss.Tower n B) (hT : T.IsClosed) {X : Type u} [TopologicalSpace X] {S : Type w}
    {τ : X → S} (M : CellModel τ B) [Fact (IsEntrAntisymm τ)]
    [Fact (IsEntrAntisymm (CMshAux T hT M).topStrat)] (a : T.top) :
    (MeshTower.topIso _ _ ((etrsGenCMshAuxIso T hT M).top.symm a)).1 =
      (CMshAux.topModel T hT M).ι a := by
  have e := etrsGenCMshAuxIso_top T hT M ((etrsGenCMshAuxIso T hT M).top.symm a)
  rw [OrderIso.apply_symm_apply] at e
  rw [← (CMshAux.topModel T hT M).ι_cell (MeshTower.topIso _ _ _)]
  exact congrArg _ e.symm

variable {n : ℕ}

open Classical in
/-- **The cellwise maps into the refined tower of a framed subdivision are singular.** -/
theorem isSingular_subdivHom (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) (y : Y.X) :
    (subdivHom Y X F h hinj htop y).IsSingular :=
  MeshTower.isSingular_refineHom (cellMsh X) (isClosedTower_cellMsh X) (cellImgPiece Y X h)
    (isGood_cellImgPiece Y X h hinj) (levelPartition_cellImgPiece Y X F h hinj htop) pointStrat
    (fun _ _ b' _ => ⟨b', rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ => Set.subsingleton_of_subsingleton.isPreconnected)
    (fun _ _ => Set.Subsingleton.isPreconnected fun a _ b _ => Subsingleton.elim (α := PUnit) a b)
    y _ _

end FCT.Mesh

namespace FCT.Mesh

open CategoryTheory FCT.Truss

variable {n : ℕ}

/-- **`ETrsGen (cellMsh C) ≅ cellTower C`** (DD Obs 4.108 for cell meshes, `etrsGenCMshAuxIso`). -/
def cellEtrsGenIso (C : FlFrCellComplex.{0} n) :
    Tower.Iso (ETrsGen (cellMsh C) ((cellMsh C).hasEntrBundles_of_isClosedTower
      (isClosedTower_cellMsh C))) (cellTower C) pointModel.{0, 0, 0}.fposIso :=
  etrsGenCMshAuxIso (B := PartOrd.of PUnit.{1}) (cellTower C) (isClosed_cellTower C)
    pointModel.{0, 0, 0}

open Classical in
/-- **The cellwise map of complexes into the mesh complex of the refined tower**: the realization of
`subdivHom y` on entrance path trusses (singular by `isSingular_subdivHom`), read through
`ETrsGen (cellMsh Y^{≥ y}) ≅ cellTower Y^{≥ y}` (`etrsGenCMshAuxIso`) and the identification of
the gradient complex of `cellTower Y^{≥ y}` with `Y^{≥ y}`. -/
def subdivCellHom (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) (y : Y.X) :
    Y.flSubcell y ⟶ NMesh.meshCplx (subdivTower Y X F h hinj htop)
      (isClosedTower_subdivTower Y X F h hinj htop) :=
  (cellTowerIso (Y.flSubcell y)).inv ≫ (ClTruss.flGradCell n).map
    ((ClTruss.homEquiv _ _ (isClosed_cellTower _) (NMesh.isClosed_etrsPt _ _)).symm
      ⟨(ETrsGen.map ((cellMsh (Y.flSubcell y)).hasEntrBundles_of_isClosedTower
          (isClosedTower_cellMsh _))
        ((subdivTower Y X F h hinj htop).hasEntrBundles_of_isClosedTower
          (isClosedTower_subdivTower Y X F h hinj htop))
        (subdivHom Y X F h hinj htop y)).conj
        (cellEtrsGenIso (Y.flSubcell y))
        (Tower.reBaseIso _ NMesh.ptIso).symm OrderHom.id
        (fun _ => Subsingleton.elim (α := PUnit.{1}) _ _),
      (Tower.Hom.isSingular_conj_iff _ _ _ _ _).2
        ((MeshTower.isSingular_map_iff _ _ _).2 (isSingular_subdivHom Y X F h hinj htop y))⟩)

open Classical in
/-- **The cellwise map of complexes is the cell inclusion**: read through `subdivCplxIso`, it sends
a cell `z` of `Y^{≥ y}` to `z`. -/
theorem subdivCplxIso_subdivCellHom (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) (y : Y.X)
    (z : (Y.flSubcell y).obj.X) :
    subdivCplxIso Y X F h hinj htop ((subdivCellHom Y X F h hinj htop y).hom.1 z) = z.1 := by
  have hu := etrsGenCMshAuxIso_top_symm (B := PartOrd.of PUnit.{1}) (cellTower (Y.flSubcell y))
    (isClosed_cellTower (Y.flSubcell y)) pointModel.{0, 0, 0} ((cellTopIso (Y.flSubcell y)).symm z)
  have hx : (subdivCellHom Y X F h hinj htop y).hom.1 z =
      (Tower.reBaseIso _ NMesh.ptIso).symm.top
        ((ETrsGen.map ((cellMsh (Y.flSubcell y)).hasEntrBundles_of_isClosedTower
            (isClosedTower_cellMsh _))
          ((subdivTower Y X F h hinj htop).hasEntrBundles_of_isClosedTower
            (isClosedTower_subdivTower Y X F h hinj htop))
          (subdivHom Y X F h hinj htop y)).top
            ((cellEtrsGenIso (Y.flSubcell y)).top.symm ((cellTopIso (Y.flSubcell y)).symm z))) :=
    Tower.Hom.top_conj _ _ _ _ _ ((cellTopIso (Y.flSubcell y)).symm z)
  have key : NMesh.meshCplxTopIso _ _ ((subdivCellHom Y X F h hinj htop y).hom.1 z) =
      (subdivHom Y X F h hinj htop y).topMap.fpos (MeshTower.topIso _ _
        ((cellEtrsGenIso (Y.flSubcell y)).top.symm ((cellTopIso (Y.flSubcell y)).symm z))) := by
    change MeshTower.topIso _ _ ((Tower.reBaseIso _ NMesh.ptIso).top _) = _
    rw [hx, Tower.Iso.top_symm, OrderIso.apply_symm_apply]
    exact MeshTower.topIso_top_map _ _ _ _
  change (subdivModel Y X F h hinj htop).fposIso (NMesh.meshCplxTopIso _ _ _) = z.1
  rw [key]
  apply CellModel.cell_eq
  rw [StratMap.fpos_val]
  erw [hu]
  have hp : (cellMsh (Y.flSubcell y)).topStrat ((cellModel (Y.flSubcell y)).pt z) =
      (CMshAux.topModel (B := PartOrd.of PUnit.{1}) (cellTower (Y.flSubcell y))
        (isClosed_cellTower (Y.flSubcell y)) pointModel.{0, 0, 0}).ι
          ((cellTopIso (Y.flSubcell y)).symm z) :=
    (cellModel (Y.flSubcell y)).label_pt z
  rw [← hp, ← (subdivHom Y X F h hinj htop y).topMap.comm]
  refine (topStrat_subdivTower_eq_iff Y X F h hinj htop _ _).2 ?_
  rw [subdivLab_subdivPt, subdivTopHomeo_subdivHom, subdivLab_topMap Y X F h htop]
  exact congrArg Subtype.val ((cellModel (Y.flSubcell y)).leastVertex_pt z).symm

/-- A finite family of pairwise comparable elements has a lower bound among them. -/
lemma exists_forall_le_of_comparable {P : Type*} [PartialOrder P] {m : ℕ} (x : Fin (m + 1) → P)
    (hx : ∀ i j, x i ≤ x j ∨ x j ≤ x i) : ∃ a, ∀ i, a ≤ x i := by
  obtain ⟨a, ⟨i₀, rfl⟩, hmin⟩ := (Set.finite_range x).exists_minimal (Set.range_nonempty x)
  exact ⟨x i₀, fun i => (hx i₀ i).elim id fun h => hmin ⟨i, rfl⟩ h⟩

/-- The vertices of a simplex of a framed regular cell complex are pairwise comparable. -/
lemma _root_.FCT.Geometry.FrCellComplex.comparable_of_isSimplex {C : FrCellComplex.{u} n} {m : ℕ}
    {x : Fin (m + 1) → C.X} (hx : C.K.IsSimplex x) (i j : Fin (m + 1)) :
    x i ≤ x j ∨ x j ≤ x i := by
  obtain ⟨-, hch⟩ := (C.isFace_iff _).1 ⟨_, _, hx, rfl⟩
  by_cases e : x i = x j
  · exact Or.inl e.le
  · exact hch ⟨i, rfl⟩ ⟨j, rfl⟩ e

open Classical in
/-- **DD Lemma 4.133 (framed subdivisions are flat)**, for given cellwise maps: a framed regular
cell complex `Y` with a framed subdivision `F : CStr Y → CStr X` of a combinatorially flat `X`
whose cellwise maps `h y : cellMsh (Y^{≥ y}) → cellMsh X` are levelwise injective is combinatorially
flat. Its cellular poset is that of the mesh complex of `subdivTower` (`subdivCplxIso`), and on
each closed cell `Y^{≥ y}` this identification is an injective final-vector map
(`subdivCellHom`, `subdivCplxIso_subdivCellHom`), which carries the framing of `Y^{≥ y}` to that
of the mesh complex (`FrCellComplex.isSimplex_comp_iff_of_isFinalVecMap`). Every simplex and every
`1`-simplex of `Y` lies in the closed cell of its least vertex, so the framings agree, and
`IsCombFlat.of_equiv` applies. -/
theorem isCombFlat_of_subdivHom (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) : Y.IsCombFlat := by
  have key : ∀ y (z : (Y.flSubcell y).obj.X), (subdivCellHom Y X F h hinj htop y).hom.1 z =
      (subdivCplxIso Y X F h hinj htop).symm z.1 := fun y z =>
    (subdivCplxIso Y X F h hinj htop).eq_symm_apply.2
      (subdivCplxIso_subdivCellHom Y X F h hinj htop y z)
  have hcell : ∀ y, (Y.flSubcell y).obj.IsCell := fun y => ⟨⟨y, le_rfl⟩, fun z => z.2⟩
  have hinj' : ∀ y, Function.Injective (subdivCellHom Y X F h hinj htop y).hom.1 :=
    fun y a b hab => Subtype.ext ((subdivCplxIso Y X F h hinj htop).symm.injective
      ((key y a).symm.trans (hab.trans (key y b))))
  have hsimp : ∀ y {m : ℕ} (x : Fin (m + 1) → (Y.flSubcell y).obj.X),
      Y.K.IsSimplex (Subtype.val ∘ x) ↔ (NMesh.meshCplx (subdivTower Y X F h hinj htop)
        (isClosedTower_subdivTower Y X F h hinj htop)).obj.K.IsSimplex
          ((subdivCplxIso Y X F h hinj htop).symm ∘ (Subtype.val ∘ x)) := fun y m x => by
    have := FrCellComplex.isSimplex_comp_iff_of_isFinalVecMap (Y.flSubcell y).property (hcell y)
      (NMesh.meshCplx _ _).property (subdivCellHom Y X F h hinj htop y).hom.2 (hinj' y) x
    have hfx : (subdivCellHom Y X F h hinj htop y).hom.1 ∘ x =
        (subdivCplxIso Y X F h hinj htop).symm ∘ (Subtype.val ∘ x) := funext fun i => key y (x i)
    rw [hfx] at this
    exact this
  refine IsCombFlat.of_equiv (subdivCplxIso Y X F h hinj htop).symm.toEquiv
    (fun {m} x => ⟨fun hx => ?_, fun hx => ?_⟩) (fun a b hab hab' => ?_)
    (NMesh.meshCplx _ _).property
  · obtain ⟨a, ha⟩ := exists_forall_le_of_comparable x (Y.comparable_of_isSimplex hx)
    exact (hsimp a (fun i => ⟨x i, ha i⟩)).1 hx
  · obtain ⟨a, ha⟩ := exists_forall_le_of_comparable x fun i j =>
      ((NMesh.meshCplx _ _).obj.comparable_of_isSimplex hx i j).imp
        (subdivCplxIso Y X F h hinj htop).symm.le_iff_le.1
        (subdivCplxIso Y X F h hinj htop).symm.le_iff_le.1
    exact (hsimp a (fun i => ⟨x i, ha i⟩)).2 hx
  · have hcmp := Y.comparable_of_isSimplex hab 0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcmp
    have hlab : ∀ y (a' b' : (Y.flSubcell y).obj.X) (h₁ : Y.K.IsSimplex ![a'.1, b'.1])
        (h₂ : (NMesh.meshCplx (subdivTower Y X F h hinj htop)
          (isClosedTower_subdivTower Y X F h hinj htop)).obj.K.IsSimplex
            ![(subdivCplxIso Y X F h hinj htop).symm a'.1,
              (subdivCplxIso Y X F h hinj htop).symm b'.1]),
        Y.F.lab h₁ = (NMesh.meshCplx _ _).obj.F.lab h₂ := fun y a' b' h₁ h₂ => by
      have h₁' : (Y.flSubcell y).obj.K.IsSimplex ![a', b'] := OrdComplex.isSimplex_induce_pair.2 h₁
      have := (FrCellComplex.isSimplex_comp_of_isFinalVecMap (Y.flSubcell y).property (hcell y)
        (NMesh.meshCplx _ _).property (subdivCellHom Y X F h hinj htop y).hom.2 (hinj' y)).2 h₁'
        ((key y a').symm ▸ (key y b').symm ▸ h₂)
      refine (Framing.lab_induce Y.F (Ici y) h₁' h₁).symm.trans (this.symm.trans ?_)
      exact ((NMesh.meshCplx _ _).obj.F.lab_congr h₂ (key y a').symm (key y b').symm).symm
    rcases hcmp with hle | hle
    · exact hlab a ⟨a, le_rfl⟩ ⟨b, hle⟩ hab hab'
    · exact hlab b ⟨a, hle⟩ ⟨b, le_rfl⟩ hab hab'

/-- **Framed subdivisions are flat** (DD Lemma 4.133): a framed regular cell complex `Y` that
admits a framed subdivision (with levelwise injective cellwise maps) of an `n`-framed regular cell
`X` is combinatorially flat (`isCombFlat_of_subdivHom`; that `X` is a cell is not needed). -/
theorem framedSubdivFlat : FramedSubdivFlat n := fun Y X _ F hF => by
  choose h hinj htop using hF
  exact isCombFlat_of_subdivHom Y X F h hinj htop

open Classical in
/-- **DD Cor 4.134 for arbitrary framed regular cell complexes** (corrected as in
`isFramedSubdivInj_iff`): a stratified coarsening `F : CStr Y → CStr X` onto the classifying
stratification of a combinatorially flat `X` is a framed subdivision with levelwise injective
cellwise maps exactly when `Y` is combinatorially flat (DD Lemma 4.133, `isCombFlat_of_subdivHom`)
and `F` is, on the cellular models, the top component of a mesh coarsening
`cellMsh Y → cellMsh X`. -/
theorem isFramedSubdivInjGen_iff_coarsening (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X)) :
    IsFramedSubdivInjGen Y X F ↔
      ∃ hY : Y.IsCombFlat,
        ∃ h : (cellMsh ⟨Y, hY⟩).Hom (cellMsh X) (StratMap.id pointStrat), h.IsCoarsening ∧
          ∀ p, (cellModel X).φ (h.topMap.toFun p) =
            F.toHomeomorph ((cellModel (⟨Y, hY⟩ : FlFrCellComplex.{0} n)).φ p) := by
  refine ⟨fun hF => ?_, fun ⟨hY, hc⟩ => (isFramedSubdivInj_iff ⟨Y, hY⟩ X F).2 hc⟩
  have hY : Y.IsCombFlat := by
    choose h hinj htop using hF
    exact isCombFlat_of_subdivHom Y X F h hinj htop
  exact ⟨hY, framedSubdivInjCoarsening ⟨Y, hY⟩ X F hF⟩

end FCT.Mesh
