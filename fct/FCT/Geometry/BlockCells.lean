module

public import FCT.Geometry.BlockShelling
public import FCT.Geometry.ClosedCells

/-!
# Closed truss blocks are regular cells (DD Lemma 3.3.23)

DD Lemma 3.3.23 (arXiv numbering 3.27): the realisation of a closed truss block is a regular
cell.  Its proof in DD goes through the combinatorial route, Lemmas 3.3.24 (purity), 3.3.25
(shellability) and 3.3.26 (thinness), and Björner's recognition of shellable thin complexes as PL
spheres.  The recognition step is not available (neither in Mathlib nor in Tau Ceti), so the
geometric conclusion is drawn from the cell frames of `FCT.Geometry.ClosedCells` instead, and the
combinatorial half is recorded alongside it:

* **`STower.standardSpherePair_boundary`**: in a fibrewise closed tower over a one-point base the
  link `spanned (Ioi x)` of every element `x` is a PL sphere of dimension `totalDim (dimSig x) - 1`
  (cell frames, `STower.hasCellFrame`).
* **`STower.isRegularCell_block`**: for a block of dimension `d + 1` (an initial element `x`), the
  boundary complex is pure and shellable (`STower.isShellable_boundary`) and the realised link is
  a PL `d`-sphere.

## Checks

The point, the closed interval `s ≺ r ≺ s` and the closed square (the trivial bundle with fibre
the closed interval over the closed interval): their boundaries are pure and shellable of
dimensions `-1` (the empty facet), `0` and `1`.
-/

@[expose] public section

open Set TauCeti.AbstractSimplicialComplex FCT.Geometry

namespace FCT.Truss.STower

universe u

variable {B : PartOrd.{u}}

/-- **Links in fibrewise closed towers are PL spheres**: over a one-point base, the link of every
element `x` of a fibrewise closed tower is a standard sphere of dimension
`totalDim (dimSig x) - 1`. -/
theorem standardSpherePair_boundary [Finite B] [Subsingleton B] {n : ℕ} {F : PartOrd.{u}}
    (T : STower B n F) (hT : T.IsFibClosed) (x : F) :
    StandardSpherePair (spanned (Ioi x)) ∅ (totalDim (T.dimSig x)) 0 := by
  classical
  have := T.finite_top
  let := Fintype.ofFinite F
  have h := hasCellFrame (dB := fun _ => 0) (fun b => hasCellFrame_of_subsingleton b) T hT x
  rw [zero_add] at h
  exact h.standardSpherePair

/-- **Closed truss blocks are regular cells** (DD Lemma 3.3.23, with Lemmas 3.3.24 and 3.3.25):
for a block of dimension `d + 1` over a point, the boundary complex is pure of dimension `d` and
shellable, and the realised link of the initial element is a PL `d`-sphere. -/
theorem isRegularCell_block [Finite B] [Subsingleton B] {n : ℕ} {F : PartOrd.{u}}
    (T : STower B n F) [DecidableEq F] (hT : T.IsFibClosed) {x : F} (hx : ∀ y, x ≤ y) {d : ℕ}
    (hd : totalDim (T.dimSig x) = d + 1) :
    (PreAbstractSimplicialComplex.IsPure
        (orderComplex (Ioi x)).toPreAbstractSimplicialComplex d ∧
      IsShellable (orderComplex (Ioi x)).toPreAbstractSimplicialComplex d) ∧
      StandardSpherePair (spanned (Ioi x)) ∅ (d + 1) 0 :=
  ⟨isShellable_boundary T hT hx hd, hd ▸ standardSpherePair_boundary T hT x⟩

/-! ### Checks -/

section Checks

open FCT.Truss.Coord FCT.Truss.LSTower FCT.Truss.OneTrussStr FCT.Truss.Bundle

/-- The regular element of the closed interval `s ≺ r ≺ s` lies below everything. -/
lemma mid_le : ∀ a : Coord 3 0, (⟨1⟩ : Coord 3 0) ≤ a := by decide

lemma isClosed_str_three : (str 3 0).IsClosed := by
  unfold OneTrussStr.IsClosed
  decide

/-- The closed interval, as a tower of height one over the point. -/
abbrev intervalTower : STower (PartOrd.of PUnit.{1}) 1 (PartOrd.of (Coord 3 0)) :=
  pointTowerOf (str 3 0)

/-- The closed square: the trivial bundle with fibre the closed interval over the closed
interval. -/
abbrev squareTower : STower (PartOrd.of PUnit.{1}) 2
    (PartOrd.of (PullTotal (pointBundle (str 3 0)) (OrderHom.const (Coord 3 0) PUnit.unit))) :=
  .snoc (E := PartOrd.of (Coord 3 0)) intervalTower
    ((pointBundle (str 3 0)).pullback (OrderHom.const (Coord 3 0) PUnit.unit))

lemma intervalTower_isFibClosed : intervalTower.IsFibClosed :=
  ⟨trivial, fun _ => (isClosed_ofOrderIso _).2 isClosed_str_three⟩

lemma squareTower_isFibClosed : squareTower.IsFibClosed :=
  ⟨intervalTower_isFibClosed, fun _ => (isClosed_ofOrderIso _).2
    ((isClosed_ofOrderIso _).2 isClosed_str_three)⟩

/-- The centre of the square. -/
def squareCentre : PullTotal (pointBundle (str 3 0)) (OrderHom.const (Coord 3 0) PUnit.unit) :=
  ⟨(⟨1⟩, ⟨1⟩), rfl⟩

/-- **The point**: its boundary is the empty complex, with the single empty facet. -/
example : ∃ L, IsFacetList (Ioi (PUnit.unit : PartOrd.of PUnit.{1}))
    (totalDim ((STower.base : STower (PartOrd.of PUnit.{1}) 0 _).dimSig PUnit.unit)) L := by
  exact exists_isFacetList_boundary (B := PartOrd.of PUnit.{1}) STower.base
    (show (STower.base : STower (PartOrd.of PUnit.{1}) 0 _).IsFibClosed from trivial) PUnit.unit
    fun _ => le_rfl

/-- **The closed interval**: its boundary, the two endpoints, is pure of dimension `0` and
shellable. -/
example : PreAbstractSimplicialComplex.IsPure
      (orderComplex (Ioi (⟨1⟩ : PartOrd.of (Coord 3 0)))).toPreAbstractSimplicialComplex 0 ∧
    IsShellable (orderComplex (Ioi (⟨1⟩ : PartOrd.of (Coord 3 0)))).toPreAbstractSimplicialComplex
      0 :=
  isShellable_boundary intervalTower intervalTower_isFibClosed mid_le rfl

/-- **The closed square**: its boundary, a circle of four vertices and four edges, is pure of
dimension `1` and shellable. -/
example : PreAbstractSimplicialComplex.IsPure
      (orderComplex (Ioi (squareCentre : PartOrd.of (PullTotal (pointBundle (str 3 0))
        (OrderHom.const (Coord 3 0) PUnit.unit))))).toPreAbstractSimplicialComplex 1 ∧
    IsShellable (orderComplex (Ioi (squareCentre : PartOrd.of (PullTotal (pointBundle (str 3 0))
        (OrderHom.const (Coord 3 0) PUnit.unit))))).toPreAbstractSimplicialComplex 1 :=
  isShellable_boundary squareTower squareTower_isFibClosed
    (fun z => ⟨mid_le z.1.1, mid_le z.1.2⟩) rfl

/-- The link of the centre of the square is a PL circle. -/
example : StandardSpherePair (spanned (Ioi (squareCentre : PartOrd.of (PullTotal
    (pointBundle (str 3 0)) (OrderHom.const (Coord 3 0) PUnit.unit))))) ∅ 2 0 :=
  standardSpherePair_boundary squareTower squareTower_isFibClosed squareCentre

end Checks

end FCT.Truss.STower
