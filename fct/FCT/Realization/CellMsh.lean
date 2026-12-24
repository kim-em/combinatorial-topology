module

public import FCT.Realization.SubdivStrat
public import FCT.Realization.MapReal
public import FCT.Realization.MeshCells
public import FCT.Geometry.SubCells

/-!
# Cell meshes and framed subdivisions

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Term 4.126 (cell meshes),
Term 4.130 (cell inclusions), Defn 4.131 (framed subdivisions) and Cor 4.134 (framed subdivisions
are mesh coarsenings).

The **cell mesh** `CellMsh C` of a combinatorially flat framed regular cell complex `C` is the
classifying mesh of a closed truss whose gradient complex is `C` (F1's equivalence
`ClTruss.flEquivalence`, DD Thm 3.2). Its top total space is cellularly modelled by the cellular
poset of `C`, so it is the classifying stratification `CStr C`, and maps of complexes realize to
maps of cell meshes whose top components are the realized poset maps.

* `OrdReal.homeoOfOrderIso`, **`CellModel.reindex`**: cellular models move along order
  isomorphisms of posets; `CellModel.Compat.reindex`.
* **`CMshAux.topModel`**: the top total space of a classifying mesh is cellularly modelled by the
  top total poset of the truss tower, and **`CMshAux.compat_topMap`**: the realization of a map of
  closed truss towers has, on these models, the realized top map of posets as its top component.
* `MeshTower.Hom.topMap_comp`: top components compose; **`MeshTower.Hom.eqv_of_topMap_eq`**: maps
  out of a tower with surjective projections (`MeshTower.ProjSurj`, e.g. a closed tower,
  `projSurj_of_isClosedTower`) are determined by their top components.
* **`cellMsh C`**, `isClosedTower_cellMsh`, **`cellModel C : CellModel (cellMsh C).topStrat C.X`**.
* **`cellMshMap f`**: a map `f : C ⟶ D` of combinatorially flat complexes realizes to a map of cell
  meshes over the point, and **`cellModel_topMap`**: its top component is `|f|` on the models.
* **`MeshTower.Hom.restrCell`**: the restriction of a map out of `cellMsh Y` to the cell mesh of the
  closed cell `Y^{≥ y}`, through the realized cell inclusion, and **`cellModel_restrCell`**.
* **`IsFramedSubdiv`** (DD Defn 4.131): a subdivision `F : CStr Y → CStr X` whose restriction to
  each closed cell `Y^{≥ y}` is the top component of a map of meshes
  `cellMsh (Y^{≥ y}) → cellMsh X`.
* **`isFramedSubdiv_of_isCoarsening`**: the "if" direction of DD Cor 4.134. A mesh coarsening
  `cellMsh Y → cellMsh X` is, on the cellular models, a framed subdivision.
* `FramedSubdivCoarsening Y X`: the literal "only if" direction of DD Cor 4.134. It fails in
  general (a prose counterexample, not formalized): the identity of `|Δ P|` is a framed
  subdivision of the vertical `2`-framed `1`-cell by the horizontal one, but no mesh coarsening
  exists (see its docstring). The cellwise maps of meshes must not collapse levels.
* `MeshTower.Hom.IsLevelInj` (with `IsCoarsening.isLevelInj`, `IsLevelInj.comp`) and
  **`IsFramedSubdivInj`**: framed subdivisions whose cellwise maps are levelwise injective.
  **`isFramedSubdivInj_of_isCoarsening`**: the "if" direction for them, given the named statement
  `CellInclLevelInj` (realized cell inclusions are levelwise injective). The "only if" direction
  is the named statement `FramedSubdivInjCoarsening`, not proved here.

**Narrowings.** Complexes are combinatorially flat (F1's `FlFrCellComplex`). DD Lemma 4.133
(framed subdivisions are flat) is avoided by assuming this of `Y`, which DD needs anyway in order
to form `cellMsh Y`. DD's "framed map of meshes" is a map of mesh towers over the identity of the
point (`NMesh.Hom`). DD states the corollary for a framed regular cell `X`; nothing here uses that.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory FCT.Geometry FCT.Truss

namespace FCT.Mesh

universe u v w

/-! ### Cellular models along order isomorphisms -/

namespace OrdReal

variable {P Q : Type w} [PartialOrder P] [PartialOrder Q] [DecidableEq P] [DecidableEq Q]

/-- The **realization of an order isomorphism**, a homeomorphism `|Δ P| ≃ₜ |Δ Q|`. -/
def homeoOfOrderIso (e : P ≃o Q) : OrdReal P ≃ₜ OrdReal Q where
  toFun := OrdReal.map e.toOrderEmbedding.toOrderHom
  invFun := OrdReal.map e.symm.toOrderEmbedding.toOrderHom
  left_inv x := by
    rw [OrdReal.map_map_of_eqOn _ _ OrderHom.id fun p _ => e.symm_apply_apply p, OrdReal.map_id]
    rfl
  right_inv x := by
    rw [OrdReal.map_map_of_eqOn _ _ OrderHom.id fun p _ => e.apply_symm_apply p, OrdReal.map_id]
    rfl
  continuous_toFun := (OrdReal.map _).continuous
  continuous_invFun := (OrdReal.map _).continuous

@[simp] lemma homeoOfOrderIso_apply (e : P ≃o Q) (x : OrdReal P) :
    homeoOfOrderIso e x = OrdReal.map e.toOrderEmbedding.toOrderHom x := rfl

end OrdReal

namespace CellModel

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {P Q : Type w} [PartialOrder P] [PartialOrder Q]

open Classical in
/-- **A cellular model reindexed along an order isomorphism** of posets. -/
def reindex (M : CellModel τ P) (e : P ≃o Q) : CellModel τ Q where
  φ := M.φ.trans (OrdReal.homeoOfOrderIso e)
  ι := M.ι ∘ e.symm
  injective := M.injective.comp e.symm.injective
  label x := by
    change τ x = M.ι (e.symm (OrdReal.leastVertex (OrdReal.map e.toOrderEmbedding.toOrderHom
      (M.φ x))))
    rw [OrdReal.leastVertex_map, M.label]
    exact congrArg M.ι (e.symm_apply_apply _).symm

open Classical in
lemma reindex_φ (M : CellModel τ P) (e : P ≃o Q) (x : X) :
    (M.reindex e).φ x = OrdReal.map e.toOrderEmbedding.toOrderHom (M.φ x) := rfl

variable {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {P' Q' : Type w} [PartialOrder P'] [PartialOrder Q']

/-- **Compatibility moves along reindexing**, for any map of posets agreeing with the conjugate. -/
theorem Compat.reindex [DecidableEq P'] [DecidableEq Q'] {M : CellModel τ P}
    {M' : CellModel τ' P'} {f : StratMap τ τ'} {α : P →o P'} (h : M.Compat M' f α) (e : P ≃o Q)
    (e' : P' ≃o Q') (β : Q →o Q') (hβ : ∀ q, β q = e' (α (e.symm q))) :
    (M.reindex e).Compat (M'.reindex e') f β where
  φ_apply x := by
    classical
    rw [reindex_φ, reindex_φ, h.φ_apply]
    have h₁ := OrdReal.map_map_of_eqOn α e'.toOrderEmbedding.toOrderHom
      (e'.toOrderEmbedding.toOrderHom.comp α) (x := M.φ x) fun _ _ => rfl
    have h₂ := OrdReal.map_map_of_eqOn e.toOrderEmbedding.toOrderHom β
      (e'.toOrderEmbedding.toOrderHom.comp α) (x := M.φ x) fun p _ => by
        change β (e p) = e' (α p)
        rw [hβ, e.symm_apply_apply]
    convert h₁.trans h₂.symm
  lab_ι q := by
    change f.lab (M.ι (e.symm q)) = M'.ι (e'.symm (β q))
    rw [h.lab_ι, hβ, e'.symm_apply_apply]

end CellModel

/-! ### The top cellular model of a classifying mesh -/

/-- **The top total space of a classifying mesh is cellularly modelled by the top total poset**
of the truss tower: the realized cellular models of the stages, read at the top. -/
def CMshAux.topModel : {n : ℕ} → {B : PartOrd.{w}} → [Fintype B] → [DecidableEq B] →
    (T : Truss.Tower n B) → (hT : T.IsClosed) → {X : Type u} → [TopologicalSpace X] →
    {S : Type v} → {τ : X → S} → (M : CellModel τ B) →
    CellModel (CMshAux T hT M).topStrat T.top
  | 0, _, _, _, _, _, _, _, _, _, M => M
  | _ + 1, _, _, _, ⟨E, p, t⟩, ⟨hc, ht⟩, _, _, _, _, M =>
    letI := p.fintypeTotal
    letI : DecidableEq E := Classical.decEq _
    CMshAux.topModel t ht (MeshFamily.realCellModel p hc M)

/-- **The realization of a map of closed truss towers is the realized top map on the top
models**: the top component of `CMshAux.map c` is compatible with the top total map of `c`. -/
theorem CMshAux.compat_topMap : {n : ℕ} → {B B' : PartOrd.{w}} → [Fintype B] →
    [DecidableEq B] → [Fintype B'] → [DecidableEq B'] → {T : Truss.Tower n B} →
    {T' : Truss.Tower n B'} → (hT : T.IsClosed) → (hT' : T'.IsClosed) → {α : B →o B'} →
    (c : T.Hom T' α) → {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    {M : CellModel τ B} → {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} →
    {τ' : X' → S'} → {M' : CellModel τ' B'} → {f : StratMap τ τ'} → (hM : M.Compat M' f α) →
    [DecidableEq T'.top] →
    (CMshAux.topModel T hT M).Compat (CMshAux.topModel T' hT' M')
      (CMshAux.map hT hT' c hM).topMap c.top
  | 0, _, _, _, _, _, dB', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hM, dT' => by
    obtain rfl : dT' = dB' := Subsingleton.elim _ _
    exact hM
  | _ + 1, _, _, _, _, _, _, ⟨E, p, _⟩, ⟨E', p', t'⟩, ⟨hc, ht⟩, ⟨hc', ht'⟩, _, ⟨c, h⟩, _, _, _,
    _, M, _, _, _, _, M', _, hM, dT' => by
    let := p.fintypeTotal
    let : DecidableEq E := Classical.decEq _
    let := p'.fintypeTotal
    let : DecidableEq E' := Classical.decEq _
    let : DecidableEq t'.top := dT'
    exact CMshAux.compat_topMap ht ht' h (MeshFamily.compat_realStageHom c hM)

/-! ### Top components of composites -/

/-- **Top components compose.** -/
theorem MeshTower.Hom.topMap_comp : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {B'' : Type u} → [TopologicalSpace B''] → {S'' : Type v} →
    {σ'' : B'' → S''} → {T : MeshTower n σ} → {T' : MeshTower n σ'} →
    {T'' : MeshTower n σ''} → {f : StratMap σ σ'} → {g : StratMap σ' σ''} → (h : T.Hom T' f) →
    (k : T'.Hom T'' g) → ∀ p, (h.comp k).topMap.toFun p = k.topMap.toFun (h.topMap.toFun p)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, h⟩, ⟨_, k⟩, p =>
    MeshTower.Hom.topMap_comp h k p

/-! ### Maps out of closed meshes are determined by their top components -/

/-- **Every projection of the tower is surjective**: each fibre of each stage is nonempty. -/
def MeshTower.ProjSurj : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → MeshTower n σ → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, ⟨F, T⟩ => (∀ b, ∃ z : F.total, z.1.1 = b) ∧ MeshTower.ProjSurj T

/-- Closed towers have surjective projections: the lower bound lies in every fibre. -/
theorem MeshTower.projSurj_of_isClosedTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (T : MeshTower n σ) → T.IsClosedTower → T.ProjSurj
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩ =>
    ⟨fun b => ⟨⟨(b, F.lo b), Or.inr ⟨(hF.2 b).1, rfl⟩,
      (F.lo_le_hi b).lt_or_eq.imp id fun h => ⟨(hF.2 b).2, h⟩⟩, rfl⟩,
      MeshTower.projSurj_of_isClosedTower T hT⟩

/-- **Maps out of a tower with surjective projections are determined by their top components**,
base maps included. -/
theorem MeshTower.Hom.eqv_of_topMap_eq : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} →
    T.ProjSurj → (h : T.Hom T' f) → (k : T.Hom T' g) →
    (∀ p, h.topMap.toFun p = k.topMap.toFun p) → (∀ b, f.toFun b = g.toFun b) ∧ h.Eqv k
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk => ⟨hk, trivial⟩
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨hS, hT⟩, ⟨c, h⟩, ⟨d, k⟩, hk => by
    obtain ⟨hcd, hhk⟩ := MeshTower.Hom.eqv_of_topMap_eq hT h k hk
    refine ⟨fun b => ?_, hcd, hhk⟩
    obtain ⟨z, rfl⟩ := hS b
    rw [← c.fst, ← d.fst]
    exact congrArg (fun q => q.1.1) (hcd z)

/-! ### Cell meshes -/

variable {n : ℕ}

/-- The closed truss of a combinatorially flat complex, through F1's equivalence. -/
def cellTruss (C : FlFrCellComplex.{0} n) : ClTruss.{0} n := (ClTruss.flGradCell n).objPreimage C

/-- A closed truss tower over the point presenting the closed truss of `C`. -/
def cellTower (C : FlFrCellComplex.{0} n) : Tower n (PartOrd.of PUnit.{1}) :=
  (ClTruss.exists_eq_ofTower (cellTruss C)).choose

theorem isClosed_cellTower (C : FlFrCellComplex.{0} n) : (cellTower C).IsClosed :=
  (ClTruss.exists_eq_ofTower (cellTruss C)).choose_spec.choose

theorem ofTower_cellTower (C : FlFrCellComplex.{0} n) :
    ClTruss.ofTower (cellTower C) (isClosed_cellTower C) = cellTruss C :=
  (ClTruss.exists_eq_ofTower (cellTruss C)).choose_spec.choose_spec

/-- The gradient complex of the cell tower of `C` is `C`. -/
def cellTowerIso (C : FlFrCellComplex.{0} n) :
    (ClTruss.flGradCell n).obj (ClTruss.ofTower (cellTower C) (isClosed_cellTower C)) ≅ C :=
  (ClTruss.flGradCell n).mapIso (eqToIso (ofTower_cellTower C)) ≪≫
    (ClTruss.flGradCell n).objObjPreimageIso C

/-- **The cell mesh** `CellMsh C` of a combinatorially flat framed regular cell complex (DD
Term 4.126): the classifying mesh of its closed truss. -/
def cellMsh (C : FlFrCellComplex.{0} n) : NMesh n := CMsh (cellTower C) (isClosed_cellTower C)

theorem isClosedTower_cellMsh (C : FlFrCellComplex.{0} n) : (cellMsh C).IsClosedTower :=
  isClosedTower_CMsh _ _

/-- The top total poset of the cell tower of `C` is the cellular poset of `C`. -/
def cellTopIso (C : FlFrCellComplex.{0} n) : (cellTower C).top ≃o C.obj.X :=
  FlFrCellComplex.isoOrderIso (cellTowerIso C)

/-- **The top total space of the cell mesh is the classifying stratification of `C`**: a cellular
model by the cellular poset of `C`. -/
def cellModel (C : FlFrCellComplex.{0} n) : CellModel (cellMsh C).topStrat C.obj.X :=
  (CMshAux.topModel (B := PartOrd.of PUnit.{1}) (cellTower C) (isClosed_cellTower C)
    pointModel.{0, 0, 0}).reindex (cellTopIso C)

/-- The map of closed truss towers presenting a map of complexes. -/
def cellTrussHom {C D : FlFrCellComplex.{0} n} (f : C ⟶ D) :
    ClTruss.ofTower (cellTower C) (isClosed_cellTower C) ⟶
      ClTruss.ofTower (cellTower D) (isClosed_cellTower D) :=
  (ClTruss.flGradCell n).preimage ((cellTowerIso C).hom ≫ f ≫ (cellTowerIso D).inv)

/-- **The singular map of cell towers presenting a map of complexes.** -/
def cellTowerHom {C D : FlFrCellComplex.{0} n} (f : C ⟶ D) :
    (cellTower C).Hom (cellTower D) OrderHom.id :=
  (ClTruss.homEquiv _ _ (isClosed_cellTower C) (isClosed_cellTower D) (cellTrussHom f)).1

theorem isSingular_cellTowerHom {C D : FlFrCellComplex.{0} n} (f : C ⟶ D) :
    (cellTowerHom f).IsSingular :=
  (ClTruss.homEquiv _ _ (isClosed_cellTower C) (isClosed_cellTower D) (cellTrussHom f)).2

lemma cellTowerHom_top {C D : FlFrCellComplex.{0} n} (f : C ⟶ D) (x : (cellTower C).top) :
    cellTopIso D ((cellTowerHom f).top x) = f.hom.1 (cellTopIso C x) := by
  have h₁ : (cellTowerHom f).top x = (cellTrussHom f).1 x :=
    congrArg (fun g : _ →o _ => g x) (ClTruss.top_homEquiv _ _ _ _ _)
  have h₂ : (cellTrussHom f).1 x =
      ((cellTowerIso C).hom ≫ f ≫ (cellTowerIso D).inv).hom.1 x := by
    have := (ClTruss.flGradCell n).map_preimage ((cellTowerIso C).hom ≫ f ≫ (cellTowerIso D).inv)
    rw [← this]
    rfl
  rw [h₁, h₂]
  change (cellTowerIso D).hom.hom.1 ((cellTowerIso D).inv.hom.1 (f.hom.1 _)) = _
  exact congrArg (fun g : D ⟶ D => g.hom.1 _) (cellTowerIso D).inv_hom_id

/-- **The realization of a map of complexes as a map of cell meshes** (DD Def 4.106 through
F1's equivalence). -/
def cellMshMap {C D : FlFrCellComplex.{0} n} (f : C ⟶ D) :
    (cellMsh C).Hom (cellMsh D) (StratMap.id pointStrat) :=
  CMsh.map _ _ (cellTowerHom f)

open Classical in
/-- **The top component of a realized map of complexes is the realized poset map** on the cellular
models. -/
theorem cellModel_topMap {C D : FlFrCellComplex.{0} n} (f : C ⟶ D) (p : (cellMsh C).TopSp) :
    (cellModel D).φ ((cellMshMap f).topMap.toFun p) =
      OrdReal.map ⟨f.hom.1, f.hom.2.1.1⟩ ((cellModel C).φ p) := by
  have h := (CMshAux.compat_topMap (B := PartOrd.of PUnit.{1}) (B' := PartOrd.of PUnit.{1})
    (isClosed_cellTower C) (isClosed_cellTower D) (cellTowerHom f)
    CellModel.compat_pointModel).reindex (cellTopIso C) (cellTopIso D)
    ⟨f.hom.1, f.hom.2.1.1⟩ fun q => by
      change f.hom.1 q = cellTopIso D ((cellTowerHom f).top ((cellTopIso C).symm q))
      rw [cellTowerHom_top, OrderIso.apply_symm_apply]
  exact h.φ_apply p

/-! ### Restriction to closed cells -/

/-- **The restriction of a map out of a cell mesh to the cell mesh of a closed cell**:
precomposition with the realized cell inclusion `cellMsh (Y^{≥ y}) → cellMsh Y`. -/
def MeshTower.Hom.restrCell {Y : FlFrCellComplex.{0} n} {M : NMesh n}
    (h : (cellMsh Y).Hom M (StratMap.id pointStrat)) (y : Y.obj.X) :
    (cellMsh (Y.subcell y)).Hom M (StratMap.id pointStrat) :=
  MeshTower.Hom.comp (cellMshMap (Y.subcellIncl y)) h

open Classical in
/-- **The top component of a restriction** is the top component of the map after the realized cell
inclusion. -/
theorem cellModel_restrCell {Y : FlFrCellComplex.{0} n} {M : NMesh n}
    (h : (cellMsh Y).Hom M (StratMap.id pointStrat)) (y : Y.obj.X)
    (p : (cellMsh (Y.subcell y)).TopSp) :
    (h.restrCell y).topMap.toFun p =
      h.topMap.toFun ((cellModel Y).φ.symm
        ((OrdReal.cellIncl y).toFun ((cellModel (Y.subcell y)).φ p))) := by
  refine (MeshTower.Hom.topMap_comp (cellMshMap (Y.subcellIncl y)) h p).trans ?_
  congr 1
  rw [Homeomorph.eq_symm_apply, cellModel_topMap]
  rfl

/-! ### Framed subdivisions -/

open Classical in
/-- **Framed subdivisions** (DD Defn 4.131): a subdivision `F : CStr Y → CStr X` (a stratified
coarsening of classifying stratifications) such that, for each `y`, its restriction to the closed
cell `CStr (Y^{≥ y})` is, on the cellular models, the top component of a map of cell meshes
`cellMsh (Y^{≥ y}) → cellMsh X`. -/
def IsFramedSubdiv (Y X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.obj.X → Y.obj.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X)) : Prop :=
  ∀ y : Y.obj.X, ∃ h : (cellMsh (Y.subcell y)).Hom (cellMsh X) (StratMap.id pointStrat),
    ∀ p, (cellModel X).φ (h.topMap.toFun p) = (F.cellRestr y).toFun ((cellModel (Y.subcell y)).φ p)

/-- **Mesh coarsenings of cell meshes are framed subdivisions** (the "if" direction of DD
Cor 4.134): a mesh coarsening `cellMsh Y → cellMsh X` is, conjugated by the cellular models, a
framed subdivision `CStr Y → CStr X`. The restriction to each closed cell is the restriction of
the coarsening (`MeshTower.Hom.restrCell`). -/
theorem isFramedSubdiv_of_isCoarsening {Y X : FlFrCellComplex.{0} n}
    (h : (cellMsh Y).Hom (cellMsh X) (StratMap.id pointStrat)) (hc : h.IsCoarsening) :
    ∃ F : CrsMap (OrdReal.leastVertex : OrdReal Y.obj.X → Y.obj.X)
        (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X),
      (∀ z, F.toHomeomorph z = (cellModel X).φ (h.topMap.toFun ((cellModel Y).φ.symm z))) ∧
        IsFramedSubdiv Y X F := by
  obtain ⟨F, hF⟩ := NMesh.exists_crsMap_ordReal_of_isCoarsening (cellModel Y) (cellModel X) h hc
  refine ⟨F, hF, fun y => ⟨h.restrCell y, fun p => ?_⟩⟩
  rw [cellModel_restrCell, ← hF]
  rfl

/-- **The literal converse of `isFramedSubdiv_of_isCoarsening`** (the "only if" direction of DD
Cor 4.134 with `IsFramedSubdiv`): every framed subdivision `CStr Y → CStr X` is, on the cellular
models, the top component of a mesh coarsening `cellMsh Y → cellMsh X`.

**This fails in general**, so it is recorded only as a named statement. Take for `X` the
`2`-framed vertical `1`-cell (the closed `2`-truss with a point as its first level and the closed
`1`-truss `s < r > s` as its fibre) and for `Y` the `2`-framed horizontal `1`-cell (first level
`s < r > s`, all fibres single points). Both have the cellular poset `{r < s₀, r < s₁}`, and the
identity of `|Δ {r < s₀, r < s₁}|` is a subdivision `F`. Each cell inclusion is the top component of
a map of cell meshes: on the cell `r`, the first level goes to the point, and the top component is
`F`, which is fibrewise monotone because the fibres of `cellMsh Y` are points. So `F` is a framed
subdivision. But a mesh coarsening would be a homeomorphism on the first level, from an interval
onto a point. The cellwise maps must not collapse levels: see `IsFramedSubdivInj`. -/
def FramedSubdivCoarsening (Y X : FlFrCellComplex.{0} n) : Prop :=
  ∀ F : CrsMap (OrdReal.leastVertex : OrdReal Y.obj.X → Y.obj.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X), IsFramedSubdiv Y X F →
    ∃ h : (cellMsh Y).Hom (cellMsh X) (StratMap.id pointStrat), h.IsCoarsening ∧
      ∀ p, (cellModel X).φ (h.topMap.toFun p) = F.toHomeomorph ((cellModel Y).φ p)

/-- A map of mesh towers is **levelwise injective** if its map of total spaces is injective on
every level. -/
def MeshTower.Hom.IsLevelInj : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → T.Hom T' f → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨c, h⟩ =>
    Function.Injective c.toFun ∧ MeshTower.Hom.IsLevelInj h

/-- **Mesh coarsenings are levelwise injective.** -/
theorem MeshTower.Hom.IsCoarsening.isLevelInj : {n : ℕ} → {B : Type u} →
    [TopologicalSpace B] → {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] →
    {S' : Type v} → {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} →
    {f : StratMap σ σ'} → {h : T.Hom T' f} → h.IsCoarsening → h.IsLevelInj
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨c, _⟩, ⟨⟨e, he⟩, hh⟩ =>
    ⟨fun z z' hz => e.injective (by rw [he, he, hz]), MeshTower.Hom.IsCoarsening.isLevelInj hh⟩

/-- **Composites of levelwise injective maps are levelwise injective.** -/
theorem MeshTower.Hom.IsLevelInj.comp : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {B'' : Type u} → [TopologicalSpace B''] → {S'' : Type v} →
    {σ'' : B'' → S''} → {T : MeshTower n σ} → {T' : MeshTower n σ'} →
    {T'' : MeshTower n σ''} → {f : StratMap σ σ'} → {g : StratMap σ' σ''} → {h : T.Hom T' f} →
    {k : T'.Hom T'' g} → h.IsLevelInj → k.IsLevelInj → (h.comp k).IsLevelInj
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩,
    ⟨hc, hh⟩, ⟨hd, hk⟩ =>
    ⟨fun _ _ hz => hc (hd hz), MeshTower.Hom.IsLevelInj.comp hh hk⟩

open Classical in
/-- **Framed subdivisions with levelwise injective cellwise maps**: DD Defn 4.131 with each cell
inclusion the top component of a levelwise injective map of cell meshes. This is the reading of
DD's "framed map of meshes" under which the converse of Cor 4.134 can hold (compare
`FramedSubdivCoarsening`); restrictions of mesh coarsenings to closed cells are of this kind
once realized cell inclusions are known to be levelwise injective. -/
def IsFramedSubdivInj (Y X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.obj.X → Y.obj.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X)) : Prop :=
  ∀ y : Y.obj.X, ∃ h : (cellMsh (Y.subcell y)).Hom (cellMsh X) (StratMap.id pointStrat),
    h.IsLevelInj ∧
      ∀ p, (cellModel X).φ (h.topMap.toFun p) =
        (F.cellRestr y).toFun ((cellModel (Y.subcell y)).φ p)

theorem IsFramedSubdivInj.isFramedSubdiv {Y X : FlFrCellComplex.{0} n}
    {F : CrsMap (OrdReal.leastVertex : OrdReal Y.obj.X → Y.obj.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X)} (hF : IsFramedSubdivInj Y X F) :
    IsFramedSubdiv Y X F := fun y => (hF y).imp fun _ h => h.2

/-- **Realized cell inclusions are levelwise injective**, as a named statement (not proved here:
it needs F1's `STower.IsSingMap.injective_base` transported to towers over the point). -/
def CellInclLevelInj (Y : FlFrCellComplex.{0} n) : Prop :=
  ∀ y : Y.obj.X, (cellMshMap (Y.subcellIncl y)).IsLevelInj

/-- **Mesh coarsenings of cell meshes are framed subdivisions with levelwise injective cellwise
maps**, given that realized cell inclusions are levelwise injective. -/
theorem isFramedSubdivInj_of_isCoarsening {Y X : FlFrCellComplex.{0} n}
    (hY : CellInclLevelInj Y) (h : (cellMsh Y).Hom (cellMsh X) (StratMap.id pointStrat))
    (hc : h.IsCoarsening) :
    ∃ F : CrsMap (OrdReal.leastVertex : OrdReal Y.obj.X → Y.obj.X)
        (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X),
      (∀ z, F.toHomeomorph z = (cellModel X).φ (h.topMap.toFun ((cellModel Y).φ.symm z))) ∧
        IsFramedSubdivInj Y X F := by
  obtain ⟨F, hF, hS⟩ := isFramedSubdiv_of_isCoarsening h hc
  refine ⟨F, hF, fun y => ⟨h.restrCell y, (hY y).comp hc.isLevelInj, fun p => ?_⟩⟩
  rw [cellModel_restrCell, ← hF]
  rfl

/-- **Framed subdivisions are mesh coarsenings** (the "only if" direction of DD Cor 4.134, with
levelwise injective cellwise maps), as a named statement, not proved here. The plan is to glue
the lower components of the cellwise maps: they agree on overlaps of cells
(`MeshTower.Hom.eqv_of_topMap_eq`), and fibres of the projections are connected. -/
def FramedSubdivInjCoarsening (Y X : FlFrCellComplex.{0} n) : Prop :=
  ∀ F : CrsMap (OrdReal.leastVertex : OrdReal Y.obj.X → Y.obj.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X), IsFramedSubdivInj Y X F →
    ∃ h : (cellMsh Y).Hom (cellMsh X) (StratMap.id pointStrat), h.IsCoarsening ∧
      ∀ p, (cellModel X).φ (h.topMap.toFun p) = F.toHomeomorph ((cellModel Y).φ p)

end FCT.Mesh
