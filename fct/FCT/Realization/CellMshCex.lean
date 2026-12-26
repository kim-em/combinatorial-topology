module

public import FCT.Realization.CellMsh

/-!
# The literal converse of DD Cor 4.134 fails

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Defn 4.131 and Cor 4.134.
With framed subdivisions as in `IsFramedSubdiv` (the cellwise maps are arbitrary maps of meshes),
the "only if" direction of Cor 4.134 fails (`FramedSubdivCoarsening`). This file proves it.

* `towerX`: the closed `2`-truss whose first level is a point and whose fibre over it is the
  closed `1`-truss `s < r > s` (the vertical `2`-framed `1`-cell); `towerY`: the closed `2`-truss
  whose first level is `s < r > s` and whose fibres are points (the horizontal `2`-framed `1`-cell).
  `cplxX` and `cplxY` are their gradient complexes, combinatorially flat framed regular cells.
* `k₀`: a map of truss towers `towerY → towerX` (not singular), collapsing the first level to the
  point, whose top map is the order isomorphism `e₀` exchanging the two factors.
* **`isFramedSubdiv_cex`**: the realization of `e₀` is a framed subdivision `CStr cplxY → CStr cplxX`.
  The required map of cell meshes is the realization of `k₀`, carried to the cell towers.
* **`not_isLevelInj_cex`**: no map of meshes `cellMsh cplxY → cellMsh cplxX` is levelwise
  injective, since its first level would be an injective map from an interval to a point.
* **`not_framedSubdivCoarsening_cex`**: `¬ FramedSubdivCoarsening cplxY cplxX`.

Supporting results: `OrdReal.eq_of_subsingleton`, `exists_iso_cellTower` (a closed tower is
isomorphic to the cell tower of its gradient complex), and `not_isLevelInj_CMsh` (no levelwise
injective map of classifying meshes from a tower whose first level has two elements to one whose
first level has at most one).
-/

@[expose] public section

noncomputable section

open CategoryTheory FCT.Geometry FCT.Truss FCT.Truss.LSTower FCT.Truss.OneTrussStr FCT.Truss.Coord
  FCT.Truss.Bundle

namespace FCT.Mesh

/-- The realization of a poset with at most one element has at most one point. -/
lemma OrdReal.eq_of_subsingleton {P : Type*} [PartialOrder P] [Subsingleton P]
    (x y : OrdReal P) : x = y := by
  have key : ∀ (z : OrdReal P) (a : P), z = AbstractSimplicialComplex.vertex _ a := fun z a => by
    obtain ⟨b, hb⟩ := AbstractSimplicialComplex.support_nonempty _ z
    rw [Subsingleton.elim a b]
    exact AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq _ z
      (Finset.eq_singleton_iff_unique_mem.2 ⟨hb, fun _ _ => Subsingleton.elim _ _⟩)
  obtain ⟨a, -⟩ := AbstractSimplicialComplex.support_nonempty _ x
  rw [key x a, key y a]

/-- **A closed tower over the point is isomorphic to the cell tower of its gradient complex.** -/
theorem exists_iso_cellTower {n : ℕ} (t : Tower n (PartOrd.of PUnit.{1})) (ht : t.IsClosed) :
    ∃ α, Nonempty (Tower.Iso t
      (cellTower ((ClTruss.flGradCell n).obj (ClTruss.ofTower t ht))) α) :=
  ClTruss.nonempty_towerIso_of_iso
    ((ClTruss.flGradCell n).preimageIso (cellTowerIso ((ClTruss.flGradCell n).obj
      (ClTruss.ofTower t ht)))).symm

/-- **No levelwise injective map of classifying meshes collapses a first level**: if the first
level of `T` has two elements and that of `T'` at most one, no map `CMsh T → CMsh T'` is
levelwise injective. The first level of `CMsh T` contains the two distinct vertices of `|Δ E|`,
and that of `CMsh T'` is a point. -/
theorem not_isLevelInj_CMsh {m : ℕ} (T T' : Tower (m + 1) (PartOrd.of PUnit.{1}))
    (hT : T.IsClosed) (hT' : T'.IsClosed) (h2 : ∃ a b : T.1, a ≠ b) (h1 : Subsingleton T'.1)
    (h : (CMsh T hT).Hom (CMsh T' hT') (StratMap.id pointStrat)) : ¬ h.IsLevelInj := by
  obtain ⟨E, p, t⟩ := T
  obtain ⟨E', p', t'⟩ := T'
  obtain ⟨hc, ht⟩ := hT
  obtain ⟨hc', ht'⟩ := hT'
  obtain ⟨a, b, hab⟩ := h2
  obtain ⟨c, k⟩ := h
  rintro ⟨hinj, -⟩
  let := p.fintypeTotal
  let : DecidableEq E := Classical.decEq _
  let := p'.fintypeTotal
  let : DecidableEq E' := Classical.decEq _
  have hs : ∀ z z' : (MeshFamily.realStage p' hc' pointModel.{0, 0, 0}).total, z = z' :=
    fun z z' => (MeshFamily.realHomeo p' hc' pointModel).injective
      (OrdReal.eq_of_subsingleton _ _)
  refine hab (AbstractSimplicialComplex.vertex_injective _
    ((MeshFamily.realHomeo p hc pointModel.{0, 0, 0}).symm.injective (hinj (hs _ _))))

namespace Tests.SubdivCex

/-- The point, a closed `1`-truss with one singular element. -/
abbrev Pt := Coord 1 0

/-- The closed interval `s < r > s`. -/
abbrev Iv := Coord 3 0

instance : Subsingleton Pt := ⟨fun _ _ => Coord.ext (Subsingleton.elim _ _)⟩

lemma isClosed_str_one : (str 1 0).IsClosed := by
  unfold OneTrussStr.IsClosed
  decide

lemma isClosed_str_three' : (str 3 0).IsClosed := by
  unfold OneTrussStr.IsClosed
  decide

/-- The top of the vertical cell: the closed interval over the point. -/
abbrev vTot : PartOrd.{0} :=
  PartOrd.of (PullTotal (pointBundle (str 3 0)) (OrderHom.const Pt PUnit.unit))

/-- The top of the horizontal cell: the point over the closed interval. -/
abbrev hTot : PartOrd.{0} :=
  PartOrd.of (PullTotal (pointBundle (str 1 0)) (OrderHom.const Iv PUnit.unit))

/-- **The vertical `2`-framed `1`-cell**: a point, with the closed interval over it. -/
def towerX : Tower 2 (PartOrd.of PUnit.{1}) :=
  ⟨PartOrd.of Pt, pointBundle (str 1 0),
    ⟨vTot, (pointBundle (str 3 0)).pullback (OrderHom.const Pt PUnit.unit), PUnit.unit⟩⟩

/-- **The horizontal `2`-framed `1`-cell**: the closed interval, with a point over each of its
elements. -/
def towerY : Tower 2 (PartOrd.of PUnit.{1}) :=
  ⟨PartOrd.of Iv, pointBundle (str 3 0),
    ⟨hTot, (pointBundle (str 1 0)).pullback (OrderHom.const Iv PUnit.unit), PUnit.unit⟩⟩

theorem isClosed_towerX : towerX.IsClosed :=
  ⟨fun _ => (isClosed_ofOrderIso _).2 isClosed_str_one,
    fun _ => (isClosed_ofOrderIso _).2 ((isClosed_ofOrderIso _).2 isClosed_str_three'), trivial⟩

theorem isClosed_towerY : towerY.IsClosed :=
  ⟨fun _ => (isClosed_ofOrderIso _).2 isClosed_str_three',
    fun _ => (isClosed_ofOrderIso _).2 ((isClosed_ofOrderIso _).2 isClosed_str_one), trivial⟩

/-- The vertical cell as a combinatorially flat framed regular cell complex. -/
def cplxX : FlFrCellComplex.{0} 2 :=
  (ClTruss.flGradCell 2).obj (ClTruss.ofTower towerX isClosed_towerX)

/-- The horizontal cell as a combinatorially flat framed regular cell complex. -/
def cplxY : FlFrCellComplex.{0} 2 :=
  (ClTruss.flGradCell 2).obj (ClTruss.ofTower towerY isClosed_towerY)

/-- The order isomorphism of tops exchanging the two factors. -/
def e₀ : hTot ≃o vTot where
  toFun z := ⟨(z.1.2, z.1.1), rfl⟩
  invFun z := ⟨(z.1.2, z.1.1), rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := and_comm

/-- The first level of `k₀`: the closed interval collapses to the point. -/
def c₁ : Bundle.HomOver (pointBundle (str 3 0)) (pointBundle (str 1 0))
    (OrderHom.id : PartOrd.of PUnit.{1} →o PartOrd.of PUnit.{1}) where
  toFun := OrderHom.const _ ⟨0⟩
  proj_toFun _ := rfl
  frame_mono _ _ _ _ := fLE_refl _ _

/-- The second level of `k₀`: the top map `e₀`. The fibres of `towerY` are points. -/
def c₂ : Bundle.HomOver ((pointBundle (str 1 0)).pullback (OrderHom.const Iv PUnit.unit))
    ((pointBundle (str 3 0)).pullback (OrderHom.const Pt PUnit.unit)) c₁.toFun where
  toFun := e₀.toOrderEmbedding.toOrderHom
  proj_toFun _ := Subsingleton.elim _ _
  frame_mono x s t _ := by
    obtain rfl : s = t := Subtype.ext (Subtype.ext (Prod.ext (s.2.trans t.2.symm)
      (Subsingleton.elim _ _)))
    exact fLE_refl _ _

/-- **A map of truss towers from the horizontal to the vertical cell** (not singular: the regular
element of the first level of `towerY` goes to the singular point). -/
def k₀ : towerY.Hom towerX OrderHom.id := ⟨c₁, c₂, PUnit.unit⟩

lemma k₀_top (z : towerY.top) : k₀.top z = e₀ z := rfl

lemma nontrivial_fst_of_iso {S : Tower 2 (PartOrd.of PUnit.{1})} {α} (I : Tower.Iso towerY S α) :
    ∃ a b : S.1, a ≠ b := by
  obtain ⟨E, p, t⟩ := S
  obtain ⟨i, -⟩ := I
  refine ⟨i.toOrderIso (⟨0⟩ : Iv), i.toOrderIso (⟨1⟩ : Iv), fun h => ?_⟩
  have := i.toOrderIso.injective h
  exact absurd this (by decide)

lemma subsingleton_fst_of_iso {S : Tower 2 (PartOrd.of PUnit.{1})} {α} (I : Tower.Iso towerX S α) :
    Subsingleton S.1 := by
  obtain ⟨E, p, t⟩ := S
  obtain ⟨i, -⟩ := I
  exact ⟨fun a b => i.toOrderIso.symm.injective (Subsingleton.elim (α := Pt) _ _)⟩

open Classical in
/-- **The exchange of factors is a framed subdivision** of the vertical cell by the horizontal
one: on the cellular models it is the top component of the realization of `k₀`, carried to the
cell towers. -/
theorem isFramedSubdiv_cex : ∃ E : cplxY.obj.X ≃o cplxX.obj.X,
    IsFramedSubdiv cplxY cplxX (CrsMap.ofOrderIso E) := by
  obtain ⟨αY, ⟨IY⟩⟩ := exists_iso_cellTower towerY isClosed_towerY
  obtain ⟨αX, ⟨IX⟩⟩ := exists_iso_cellTower towerX isClosed_towerX
  let k := k₀.conj IY IX OrderHom.id fun _ => Subsingleton.elim _ _
  let E : cplxY.obj.X ≃o cplxX.obj.X := (cellTopIso cplxY).symm.trans
    (IY.top.symm.trans (e₀.trans (IX.top.trans (cellTopIso cplxX))))
  have hc := (CMshAux.compat_topMap (B := PartOrd.of PUnit.{1}) (B' := PartOrd.of PUnit.{1})
    (isClosed_cellTower cplxY) (isClosed_cellTower cplxX) k
    CellModel.compat_pointModel).reindex (cellTopIso cplxY) (cellTopIso cplxX)
    E.toOrderEmbedding.toOrderHom fun q => by
      change E q = cellTopIso cplxX (k.top ((cellTopIso cplxY).symm q))
      exact (congrArg (cellTopIso cplxX) (Tower.Hom.top_conj k₀ IY IX OrderHom.id
        (fun _ => Subsingleton.elim _ _) _)).symm
  refine ⟨E, isFramedSubdiv_of_topMap (CMsh.map _ _ k) _ fun z => ?_⟩
  refine Eq.trans ?_ (hc.φ_apply ((cellModel cplxY).φ.symm z)).symm
  exact congrArg (OrdReal.map E.toOrderEmbedding.toOrderHom)
    ((cellModel cplxY).φ.apply_symm_apply z).symm

/-- **No map of meshes from the horizontal to the vertical cell mesh is levelwise injective.** -/
theorem not_isLevelInj_cex (h : (cellMsh cplxY).Hom (cellMsh cplxX) (StratMap.id pointStrat)) :
    ¬ h.IsLevelInj := by
  obtain ⟨αY, ⟨IY⟩⟩ := exists_iso_cellTower towerY isClosed_towerY
  obtain ⟨αX, ⟨IX⟩⟩ := exists_iso_cellTower towerX isClosed_towerX
  exact not_isLevelInj_CMsh _ _ _ _ (nontrivial_fst_of_iso IY) (subsingleton_fst_of_iso IX) h

/-- **The literal "only if" direction of DD Cor 4.134 fails**: there is a framed subdivision of
the vertical `2`-framed `1`-cell by the horizontal one (`isFramedSubdiv_cex`), but no mesh
coarsening between their cell meshes, since mesh coarsenings are levelwise injective. -/
theorem not_framedSubdivCoarsening_cex : ¬ FramedSubdivCoarsening cplxY cplxX := by
  intro H
  obtain ⟨E, hE⟩ := isFramedSubdiv_cex
  obtain ⟨h, hc, -⟩ := H _ hE
  exact not_isLevelInj_cex h hc.isLevelInj

end Tests.SubdivCex

end FCT.Mesh
