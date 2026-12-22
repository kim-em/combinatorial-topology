module

public import FCT.Tangle.TorusTangle
public import FCT.Tangle.TorusSaddleCMD

/-!
# The split and merge saddles are tangles (Wei's thesis Ex 4.33)

* The reference `(2, 1)` link of a strand crossing a singular height: the apex of the planar
  double cone `planarCone 1 1` (the once-marked interval to itself), an octagon with its two
  marked cells opposite (`Torus.standardSpherePair_p11`, `tabLink_p11`).
* The bare saddles are `2`-CMDs, by the lower embedding of a bare slab into its padded slab
  (`Torus.exists_lowerEmb_padSlab_mid`, `isCMDmn_splitSaddle`, `isCMDmn_mergeSaddle`).
* **`Torus.isTangle_splitSaddle`**, **`isTangle_mergeSaddle`**, and so
  `isSingularity_splitSaddle`, `isSingularity_mergeSaddle`.  At the critical time the marked
  cells off the apex have the link of `planarCone 1 1`; the others have the links of the marked
  point of `mi 1` or of the cup apex.
-/

@[expose] public section

open Set CategoryTheory FCT.Geometry FCT.Truss.STower.Completion

namespace FCT.Truss

noncomputable section

namespace Torus

open Coord Zig LSTower TotalModel

/-! ### The strand crossing a singular height -/

/-- The planar double cone from the once-marked interval to itself. -/
abbrev p11Tower : LSTower pointPoset.{0} 2 Bool :=
  planarTower (C := Cat.of Bool) (s' := false) (t' := false) (s := mi 1) (t := mi 1)
    (Boundary.terminal (intervals 1 1)).1

/-- The model of `planarCone 1 1` on nine positions. -/
def p11Model : TotalModel p11Tower.top 9 (planarTab 1 (coneLen 1 1 1) coneSigma) :=
  (planarModel (C := Cat.of Bool) (s' := false) (t' := false) (s := mi 1) (t := mi 1)
    (Boundary.terminal (intervals 1 1)).1 _ _ planarCone_spec).castN (by decide)

instance : Tab.IsPoset 9 (planarTab 1 (coneLen 1 1 1) coneSigma) := p11Model.isPoset

/-- The apex of `planarCone 1 1`. -/
abbrev p11Apex : p11Tower.top :=
  ⟨⟨PUnit.unit, (Open.sing (0 : Fin 1) : Open 1)⟩, (Open.sing (0 : Fin 1) : Open 1)⟩

/-- The edges of the link of the apex of `planarCone 1 1`. -/
def p11Edges : List (ℕ × ℕ) := [(0, 1), (0, 3), (2, 1), (2, 5), (6, 3), (6, 7), (8, 5), (8, 7)]

/-- The facets of the link of the apex of `planarCone 1 1`. -/
def p11Facet (i : Fin 8) : Finset (Tab 9 (planarTab 1 (coneLen 1 1 1) coneSigma)) :=
  tabSet fun a => a == (p11Edges.getD i.val (0, 0)).1 || a == (p11Edges.getD i.val (0, 0)).2

/-- The vectors of the link: an octagon, the strand at `(±10, 0)`. -/
def p11Vecs : List (List ℤ) :=
  [[7, 7], [10, 0], [7, -7], [0, 10], [0, 0], [0, -10], [-7, 7], [-10, 0], [-7, -7]]

/-- The duals of the vectors of an edge. -/
def p11Dual (i : Fin 8) (a : Tab 9 (planarTab 1 (coneLen 1 1 1) coneSigma)) (k : Fin 2) : ℤ :=
  let e := p11Edges.getD i.val (0, 0)
  let w := if a.val = e.1 then e.2 else e.1
  let x := p11Vecs.getD w []
  if k.val = 0 then -(x.getD 1 0) else x.getD 0 0

/-- The outer normals of the edges. -/
def p11Normals : List (List ℤ) :=
  [[7, 3], [3, 7], [7, -3], [3, -7], [-3, 7], [-7, 3], [-3, -7], [-7, -3]]

/-- The sides of the strand. -/
def p11Sides : List ℤ := [1, 1, -1, -1, 1, 1, -1, -1]

/-- The rank of a cell: its number of singular coordinates. -/
def p11Rank : List ℕ := [0, 1, 0, 1, 2, 1, 0, 1, 0]

/-- The marks of `planarCone 1 1`: odd positions in the marked interval. -/
def p11Mk (a : Tab 9 (planarTab 1 (coneLen 1 1 1) coneSigma)) : Bool :=
  (Flat.dec (TotalModel.widths (coneLen 1 1 1)) 0 a.val 3).2 % 2 == 1

lemma p11_hMe : ∀ a, p11Tower.label.obj a = p11Mk (p11Model.orderIso a) := by
  rintro ⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert i
  decide +kernel

/-- **The `(2, 1)` link pair at the apex of `planarCone 1 1`.** -/
theorem standardSpherePair_p11 :
    StandardSpherePair (spanned (Iio p11Apex)) (spanned (marked p11Tower.label ∩ Iio p11Apex))
      2 1 :=
  standardSpherePair_of_intCert p11Tower.tower
    (isFibOpen_unLast (isFibOpen_unLast trivial)) (by decide +kernel) p11Model
    (Tab.mk ⟨4, by decide⟩) rfl p11Facet (tabVec p11Vecs) (fun a => p11Rank.getD a.val 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (tabSet fun a => a != 4)
    (by decide) p11Dual (by decide) (fun i k => (p11Normals.getD i.val []).getD k.val 0)
    (fun _ => 70) (by decide) (by decide) (by decide)
    p11Tower.label p11Mk p11_hMe 1
    (by decide) (fun i k => if k.val = 0 then 0 else p11Sides.getD i.val 0) (by decide)
    (by decide)

/-- **The `(2, 1)` link pair of a strand crossing a singular height**, on its table. -/
theorem tabLink_p11 : TabLink p11Mk (Tab.mk ⟨4, by decide⟩) 2 1 := by
  have h := (tabLink_iff_of_model p11Model p11Mk (Q := marked p11Tower.label)
    (fun a => (p11_hMe a) ▸ Iff.rfl) p11Apex).1 standardSpherePair_p11
  rwa [show p11Model.orderIso p11Apex = Tab.mk ⟨4, by decide⟩ from rfl] at h

/-! ### The bare saddles are CMDs -/

/-- **A bare slab embeds into its padded slab** (the middle piece of the cover of
`isCMDmn_padSlab`). -/
theorem exists_lowerEmb_padSlab_mid {s t : Lvl2 2 2} (X : Ends s t) :
    Nonempty (LowerEmb (Boundary.tower (slabBoundary s t) X)
      (Boundary.tower (slabBoundary _ _) (padSlab X))) := by
  let π := (timePos (D := Lvl2 0 0) (padSlab X)).monotone.functor
  have a₁ : (π ⋙ Ends.constFam cupPiece) ⋙ Zig.topEnd =
      (π ⋙ Ends.padRightFam X.zig.label capPiece) ⋙ Zig.botEnd :=
    congrArg (fun H => π ⋙ H) ((Ends.constFam_topEnd cupPiece).trans
      (Ends.comp_forget_botEnd (Ends.padRight X.zig.label capPiece)).symm)
  have e₁ : concatFunctor (π ⋙ Ends.constFam cupPiece) (π ⋙ Ends.padRightFam X.zig.label capPiece)
      a₁ = (timeTower (D := Lvl2 0 0) (padSlab X)).label ⋙ Ends.forget (mi 0) (mi 0) := by
    rw [timeTower_label]; rfl
  have a₂ : (π ⋙ X.zig.label ⋙ Ends.forget (mi 2) (mi 2)) ⋙ Zig.topEnd =
      (π ⋙ Ends.constFam capPiece) ⋙ Zig.botEnd :=
    congrArg (fun H => π ⋙ H) ((Ends.comp_forget_topEnd X.zig.label).trans
      (Ends.constFam_botEnd capPiece).symm)
  have e₂ : concatFunctor (π ⋙ X.zig.label ⋙ Ends.forget (mi 2) (mi 2)) (π ⋙ Ends.constFam capPiece)
      a₂ = π ⋙ Ends.padRightFam X.zig.label capPiece := comp_padRightFam π X.zig.label capPiece a₂
  obtain ⟨qR, -⟩ := exists_lowerEmb_concatRight' (timeTower (D := Lvl2 0 0) (padSlab X)).tower
    _ _ a₁ _ e₁
  obtain ⟨qM, -⟩ := exists_lowerEmb_concatLeft' (timeTower (D := Lvl2 0 0) (padSlab X)).tower
    _ _ a₂ _ e₂
  obtain ⟨qM₃, -⟩ := ((qM.comp qR).mapLabel (Ends.forget false false)).exists_unLast'
  have key : ∀ (L) (_ : (timeTower (D := Lvl2 2 2) X).label ⋙ Ends.forget (mi 2) (mi 2) = L),
      Nonempty (LowerEmb (LSTower.unLast ((LSTower.unLast (⟨(timeTower (D := Lvl2 2 2) X).top,
        (timeTower (D := Lvl2 2 2) X).tower, L⟩ : LSTower pointPoset.{0} 1 (Zig Lvl1))).mapLabel
          (Ends.forget false false))) (Boundary.tower (slabBoundary _ _) (padSlab X))) →
      Nonempty (LowerEmb (Boundary.tower (slabBoundary s t) X)
        (Boundary.tower (slabBoundary _ _) (padSlab X))) := by
    rintro _ rfl h
    exact h
  exact key _ (by rw [timeTower_label]; rfl) ⟨qM₃⟩

/-- **A bare saddle inside a padded `2`-CMD is a `2`-CMD.** -/
theorem isCMDmn_of_padSlab {s t : Lvl2 2 2} (X : Ends s t)
    (h : (Boundary.tower (slabBoundary _ _) (padSlab X)).IsCMDmn 2) :
    (Boundary.tower (slabBoundary s t) X).IsCMDmn 2 := by
  obtain ⟨q⟩ := exists_lowerEmb_padSlab_mid X
  exact (isCMDmn_iff_cellGood 2 _).2 ⟨by decide, fun x => (q.cellGood_iff x).1 (h.cellGood _)⟩

/-- **The split saddle is a `2`-CMD.** -/
theorem isCMDmn_splitSaddle : (slabTower splitCone).IsCMDmn 2 :=
  isCMDmn_of_padSlab (s := strands) (t := exchange) splitCone isCMDmn_splitSlab

/-- **The merge saddle is a `2`-CMD.** -/
theorem isCMDmn_mergeSaddle : (slabTower mergeCone).IsCMDmn 2 :=
  isCMDmn_of_padSlab (s := exchange) (t := strands) mergeCone isCMDmn_mergeSlab

/-! ### The split saddle -/

/-- The marks of the split saddle, on its table. -/
def splitMk (a : Tab 35 splitTab) : Bool := splitMarks.getD a.val false

/-- The total dimensions of the cells of the split saddle. -/
def splitDims : List ℕ :=
  [3, 2, 3, 2, 3, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2,
   3, 2, 3, 2, 3, 2, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3]

lemma split_hMe : ∀ a, (slabTower splitCone).label.obj a = splitMk (splitModel.orderIso a) := by
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

lemma split_hD : ∀ a, totalDim ((slabTower splitCone).tower.dimSig a) =
    splitDims.getD (splitModel.orderIso a).val 0 := by
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

/-- **The split saddle is a `(2, 3)`-tangle** (Wei Ex 4.33). -/
theorem isTangle_splitSaddle : splitSaddle.IsTangle 2 := by
  refine isTangle_of_tabLinks (slabTower splitCone)
    (Boundary.isFibOpen_tower (slabBoundary _ _) splitCone) isCMDmn_splitSaddle splitModel splitMk
    split_hMe (fun a => splitDims.getD a.val 0) split_hD fun p hp => ⟨?_, ?_⟩
  · revert p; decide
  · have hp' : p.val = 11 ∨ p.val = 1 ∨ p.val = 3 ∨ p.val = 6 ∨ p.val = 8 ∨ p.val = 14 ∨
        p.val = 16 ∨ p.val = 19 ∨ p.val = 21 ∨ p.val = 24 ∨ p.val = 28 ∨ p.val = 31 ∨
        p.val = 33 := by
      revert p hp; decide
    rcases hp' with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      obtain rfl : p = Tab.mk ⟨_, by decide⟩ := Fin.ext (n := 35) h
    · have h := (tabLink_iff_of_model splitModel splitMk
        (Q := marked (slabTower splitCone).label) (fun a => (split_hMe a) ▸ Iff.rfl)
        splitApex).1 standardSpherePair_split
      rwa [show splitModel.orderIso splitApex = Tab.mk ⟨11, by decide⟩ from rfl] at h
    · exact tabLink_of_iso tabLink_mi_one _ _
        (tabMap [0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _
        (tabMap [0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_p11 _ _
        (tabMap [0, 1, 2, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0,
         0, 0, 0, 0, 0, 6, 7, 8])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_p11 _ _
        (tabMap [0, 0, 0, 1, 2, 0, 0, 3, 0, 5, 0, 0, 0,
         0, 0, 0, 0, 0, 0, 0, 6, 7, 8])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_p11 _ _
        (tabMap [0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 8])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_p11 _ _
        (tabMap [0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 8])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 0, 0, 0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_cup _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 1, 0, 3])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_cup _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 4, 5, 6, 7, 8])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)

/-- **The split saddle is a singularity.** -/
theorem isSingularity_splitSaddle : splitSaddle.IsSingularity 2 :=
  (isSingularity_splitSaddle_iff 2).2 isTangle_splitSaddle

/-! ### The merge saddle -/

/-- The marks of the merge saddle, on its table. -/
def mergeMk (a : Tab 35 mergeTab) : Bool := mergeMarks.getD a.val false

/-- The total dimensions of the cells of the merge saddle. -/
def mergeDims : List ℕ :=
  [3, 2, 3, 2, 3, 2, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2,
   1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 3, 2, 3, 2, 3]

lemma merge_hMe : ∀ a, (slabTower mergeCone).label.obj a = mergeMk (mergeModel.orderIso a) := by
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

lemma merge_hD : ∀ a, totalDim ((slabTower mergeCone).tower.dimSig a) =
    mergeDims.getD (mergeModel.orderIso a).val 0 := by
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

/-- **The merge saddle is a `(2, 3)`-tangle** (Wei Ex 4.33). -/
theorem isTangle_mergeSaddle : mergeSaddle.IsTangle 2 := by
  refine isTangle_of_tabLinks (slabTower mergeCone)
    (Boundary.isFibOpen_tower (slabBoundary _ _) mergeCone) isCMDmn_mergeSaddle mergeModel mergeMk
    merge_hMe (fun a => mergeDims.getD a.val 0) merge_hD fun p hp => ⟨?_, ?_⟩
  · revert p; decide
  · have hp' : p.val = 23 ∨ p.val = 1 ∨ p.val = 3 ∨ p.val = 6 ∨ p.val = 10 ∨ p.val = 13 ∨
        p.val = 15 ∨ p.val = 18 ∨ p.val = 20 ∨ p.val = 26 ∨ p.val = 28 ∨ p.val = 31 ∨
        p.val = 33 := by
      revert p hp; decide
    rcases hp' with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      obtain rfl : p = Tab.mk ⟨_, by decide⟩ := Fin.ext (n := 35) h
    · have h := (tabLink_iff_of_model mergeModel mergeMk
        (Q := marked (slabTower mergeCone).label) (fun a => (merge_hMe a) ▸ Iff.rfl)
        mergeApex).1 standardSpherePair_merge
      rwa [show mergeModel.orderIso mergeApex = Tab.mk ⟨23, by decide⟩ from rfl] at h
    · exact tabLink_of_iso tabLink_mi_one _ _
        (tabMap [0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _
        (tabMap [0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_cup _ _
        (tabMap [4, 5, 6, 7, 8, 1, 0, 3])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_cup _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 4,
         5, 6, 7, 8])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_p11 _ _
        (tabMap [0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 8])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_p11 _ _
        (tabMap [0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 0, 0, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 8])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_p11 _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 5, 0, 0, 6, 7, 8])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_p11 _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 5, 0, 0, 6, 7, 8])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)

/-- **The merge saddle is a singularity.** -/
theorem isSingularity_mergeSaddle : mergeSaddle.IsSingularity 2 :=
  (isSingularity_mergeSaddle_iff 2).2 isTangle_mergeSaddle

end Torus

end

end FCT.Truss
