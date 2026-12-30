module

public import FCT.Geometry.BlockSets

/-!
# Cell inclusions of framed regular cell complexes

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Term 4.130 and Defn 4.131 use
the framed regular cell `(Y^{≥ y}, G|_y)` of a cell `y` of a framed regular cell complex `(Y, G)`
and its inclusion into `Y`. The closed subcell is `FrCellComplex.subcell` (`FCT.Geometry.CellTower`)
and its inclusion is a final-vector map (`FrCellComplex.isFinalVecMap_val`,
`FCT.Geometry.BlockSets`). This file packages them as morphisms.

* **`FrCellComplex.subcellIncl C y : C.subcell y ⟶ C`**: the cell inclusion of DD Term 4.130, in
  the category of framed regular cell complexes with final-vector maps.
* `FlFrCellComplex.subcell`, **`FlFrCellComplex.subcellIncl`**: the same in the full subcategory of
  combinatorially flat complexes (every closed cell is flat, `FrCellComplex.subcell_isCombFlat`).
* **`FrCellComplex.isoOrderIso`**, `FlFrCellComplex.isoOrderIso`: an isomorphism of framed regular
  cell complexes is an order isomorphism of cellular posets.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory

namespace FCT.Geometry

universe u

namespace FrCellComplex

variable {n : ℕ} (C : FrCellComplex.{u} n)

/-- The closed subcell of `y` is a framed regular cell. -/
theorem isCell_subcell (y : C.X) : (C.subcell y).IsCell := ⟨_, C.subcell_bot y⟩

/-- **The cell inclusion** `Y^{≥ y} → Y` (DD Term 4.130), a map of framed regular cell
complexes. -/
def subcellIncl (y : C.X) : C.subcell y ⟶ C := ⟨Subtype.val, C.isFinalVecMap_val y⟩

@[simp] lemma subcellIncl_val (y : C.X) : (C.subcellIncl y).1 = Subtype.val := rfl

variable {C}

/-- **An isomorphism of framed regular cell complexes is an order isomorphism** of cellular
posets. -/
def isoOrderIso {D : FrCellComplex.{u} n} (e : C ≅ D) : C.X ≃o D.X :=
  OrderIso.ofHomInv (⟨e.hom.1, e.hom.2.1.1⟩ : C.X →o D.X) (⟨e.inv.1, e.inv.2.1.1⟩ : D.X →o C.X)
    (OrderHom.ext _ _ (funext fun x => congrArg (fun f : D ⟶ D => f.1 x) e.inv_hom_id))
    (OrderHom.ext _ _ (funext fun x => congrArg (fun f : C ⟶ C => f.1 x) e.hom_inv_id))

@[simp] lemma isoOrderIso_apply {D : FrCellComplex.{u} n} (e : C ≅ D) (x : C.X) :
    isoOrderIso e x = e.hom.1 x := rfl

@[simp] lemma isoOrderIso_symm_apply {D : FrCellComplex.{u} n} (e : C ≅ D) (x : D.X) :
    (isoOrderIso e).symm x = e.inv.1 x := rfl

end FrCellComplex

namespace FlFrCellComplex

variable {n : ℕ} (C : FlFrCellComplex.{u} n)

/-- **The closed subcell of `y`** of a combinatorially flat framed regular cell complex, again
combinatorially flat. -/
def subcell (y : C.obj.X) : FlFrCellComplex.{u} n :=
  ⟨C.obj.subcell y, C.obj.subcell_isCombFlat y⟩

/-- **The cell inclusion** of combinatorially flat complexes. -/
def subcellIncl (y : C.obj.X) : C.subcell y ⟶ C := ObjectProperty.homMk (C.obj.subcellIncl y)

@[simp] lemma subcellIncl_hom_val (y : C.obj.X) : (C.subcellIncl y).hom.1 = Subtype.val := rfl

variable {C}

/-- An isomorphism of combinatorially flat complexes is an order isomorphism of cellular
posets. -/
def isoOrderIso {D : FlFrCellComplex.{u} n} (e : C ≅ D) : C.obj.X ≃o D.obj.X :=
  FrCellComplex.isoOrderIso ((ObjectProperty.ι _).mapIso e)

@[simp] lemma isoOrderIso_apply {D : FlFrCellComplex.{u} n} (e : C ≅ D) (x : C.obj.X) :
    isoOrderIso e x = e.hom.hom.1 x := rfl

@[simp] lemma isoOrderIso_symm_apply {D : FlFrCellComplex.{u} n} (e : C ≅ D) (x : D.obj.X) :
    (isoOrderIso e).symm x = e.inv.hom.1 x := rfl

end FlFrCellComplex

end FCT.Geometry
