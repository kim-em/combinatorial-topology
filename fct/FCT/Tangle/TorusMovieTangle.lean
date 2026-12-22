module

public import FCT.Tangle.TorusSaddleTangle
public import FCT.Tangle.TorusGeneration

/-!
# The torus movie is a tangle (Wei's thesis Ex 4.33)

* `LSTower.isTangle_of_lowerEmbs`: a fibrewise open CMD each of whose cells lies in the image of
  a labelled lower embedding of a fibrewise open tangle is a tangle.
* The stationary slabs of the cup and the cap are tangles (`Torus.isTangle_stationarySlab_cup`,
  `isTangle_stationarySlab_cap`), from their models: every marked cell has the lower link of the
  cup apex or of the marked point of `mi 1`.
* A planar picture held constant over a time diagram coarsens onto its stationary slab, so it is
  a tangle (`Torus.isTangle_constPiece`).  The padded slabs are covered by the cup held constant,
  the bare slab and the cap held constant (`Torus.isTangle_padSlab`, `isTangle_splitSlab`,
  `isTangle_mergeSlab`).
* **`Torus.isTangle_movie`**: the movie is a `(2, 3)`-tangle, through its cover by the four
  slabs (`exists_movie_cover`).
* **The folds are tangles** (`Torus.isTangle_cupFold`, `isTangle_capFold`): each coarsens onto
  the stationary slab of its planar double cone (`Torus.foldSlabCoarsening`).
-/

@[expose] public section

open Set CategoryTheory FCT.Geometry FCT.Truss.STower.Completion

namespace FCT.Truss


namespace LSTower

variable {B : PartOrd.{0}} [Finite B] [Subsingleton B] {n : ℕ}

/-- **A CMD whose cells all lie in fibrewise open tangles embedded below is a tangle** (Wei
`GluingTangles.tests_lower_cover`, one embedding per cell). -/
theorem isTangle_of_lowerEmbs (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (hcmd : A.IsCMDmn m)
    (h : ∀ x : A.top, ∃ (P : LSTower B n Bool) (_ : P.tower.IsFibOpen) (_ : P.IsTangle m)
      (q : LowerEmb P A) (y : P.top), q.toFun y = x) :
    A.IsTangle m := by
  refine (A.isTangle_iff_links hA hcmd).2 fun x hx => ?_
  obtain ⟨P, hP, hT, q, y, rfl⟩ := h x
  have hy : y ∈ marked P.label := (q.label_obj y).symm.trans hx
  exact (q.link_iff hP hA m y).1 ((P.isTangle_iff_links hP hT.1).1 hT y hy)

end LSTower

noncomputable section

namespace Torus

open Coord Zig LSTower TotalModel

/-! ### Stationary slabs -/

/-- **The singular values of a stationary time diagram**: the identity. -/
theorem stationary_isSigma {j k : ℕ} (Y : Lvl2 j k) :
    IsSigma (C := Lvl1) (s' := mi j) (t' := mi k) (s := Y) (t := Y) (Ends.stationary Y)
      (fun _ => Y.zig.len) coneSigma := by
  refine ⟨fun c => rfl, fun c c' h i hi => ?_⟩
  have hc : c = c' := by
    rw [Open.ext_iff']
    have h1 := c.idx.isLt
    have h2 := c'.idx.isLt
    change c.idx.val < 2 * 0 + 1 at h1
    change c'.idx.val < 2 * 0 + 1 at h2
    omega
  subst hc
  rw [Subsingleton.elim (homOfLE h) (𝟙 c), CategoryTheory.Functor.map_id]
  simp only [coneSigma, ite_true]
  exact Hom.fs_id_val _ _

/-- `stationary_isSigma` with the length of the picture given. -/
theorem stationary_isSigma' {j k : ℕ} (Y : Lvl2 j k) (l : ℕ) (hl : Y.zig.len = l) :
    IsSigma (C := Lvl1) (s' := mi j) (t' := mi k) (s := Y) (t := Y) (Ends.stationary Y)
      (fun _ => l) coneSigma := hl ▸ stationary_isSigma Y

theorem stCup_isSigma : IsSigma (C := Lvl1) (s' := mi 0) (t' := mi 2) (s := cupPiece)
    (t := cupPiece) (Ends.stationary cupPiece) (fun _ => 1) coneSigma :=
  stationary_isSigma' cupPiece 1 rfl

theorem stCap_isSigma : IsSigma (C := Lvl1) (s' := mi 2) (t' := mi 0) (s := capPiece)
    (t := capPiece) (Ends.stationary capPiece) (fun _ => 1) coneSigma :=
  stationary_isSigma' capPiece 1 rfl

theorem stCup_isLen₃ : IsLen₃ (Ends.stationary cupPiece) _ _ stCup_isSigma (coneLen 0 1 2) := by
  rintro ⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert i
  decide +kernel

theorem stCap_isLen₃ : IsLen₃ (Ends.stationary capPiece) _ _ stCap_isSigma (coneLen 2 1 0) := by
  rintro ⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert i
  decide +kernel

/-- The table of the stationary slab of the cup. -/
abbrev stCupTab : ℕ → ℕ → Bool := slabTab 0 (fun _ => 1) coneSigma (coneLen 0 1 2) coneSigma

/-- The table of the stationary slab of the cap. -/
abbrev stCapTab : ℕ → ℕ → Bool := slabTab 0 (fun _ => 1) coneSigma (coneLen 2 1 0) coneSigma

/-- **The model of the stationary slab of the cup**: `9` cells. -/
def stCupModel : TotalModel (stationarySlab cupPiece).top 9 stCupTab :=
  slabModel (Ends.stationary cupPiece) _ _ stCup_isSigma (coneLen 0 1 2) stCup_isLen₃ (by decide)

/-- **The model of the stationary slab of the cap**: `9` cells. -/
def stCapModel : TotalModel (stationarySlab capPiece).top 9 stCapTab :=
  slabModel (Ends.stationary capPiece) _ _ stCap_isSigma (coneLen 2 1 0) stCap_isLen₃ (by decide)

instance : Tab.IsPoset 9 stCupTab := stCupModel.isPoset

instance : Tab.IsPoset 9 stCapTab := stCapModel.isPoset

/-- The marks of the stationary cup slab. -/
def stCupMk (a : Tab 9 stCupTab) : Bool :=
  [false, false, true, false, false, true, false, true, false].getD a.val false

/-- The marks of the stationary cap slab. -/
def stCapMk (a : Tab 9 stCapTab) : Bool :=
  [false, true, false, true, false, false, true, false, false].getD a.val false

lemma stCup_hMe : ∀ a, (stationarySlab cupPiece).label.obj a = stCupMk (stCupModel.orderIso a) := by
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

lemma stCap_hMe : ∀ a, (stationarySlab capPiece).label.obj a = stCapMk (stCapModel.orderIso a) := by
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

lemma stCup_hD : ∀ a, totalDim ((stationarySlab cupPiece).tower.dimSig a) =
    [3, 2, 1, 2, 3, 2, 3, 2, 3].getD (stCupModel.orderIso a).val 0 := by
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

lemma stCap_hD : ∀ a, totalDim ((stationarySlab capPiece).tower.dimSig a) =
    [3, 2, 3, 2, 3, 2, 1, 2, 3].getD (stCapModel.orderIso a).val 0 := by
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

/-- **The stationary slab of the cup is a `(2, 3)`-tangle.** -/
theorem isTangle_stationarySlab_cup : (stationarySlab cupPiece).IsTangle 2 := by
  refine isTangle_of_tabLinks (stationarySlab cupPiece) (Boundary.isFibOpen_tower _ _)
    (isCMDmn_stationarySlab isCMDmn_planar_cup) stCupModel stCupMk stCup_hMe
    (fun a => [3, 2, 1, 2, 3, 2, 3, 2, 3].getD a.val 0) stCup_hD fun p hp => ⟨?_, ?_⟩
  · revert p; decide
  · have hp' : p.val = 2 ∨ p.val = 5 ∨ p.val = 7 := by
      revert p hp; decide
    rcases hp' with h | h | h <;>
      obtain rfl : p = Tab.mk ⟨_, by decide⟩ := Fin.ext (n := 9) h
    · exact tabLink_of_iso tabLink_cup _ _ (tabMap [0, 1, 0, 3, 4, 5, 6, 7, 8])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _ (tabMap [0, 0, 0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _ (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)

/-- **The stationary slab of the cap is a `(2, 3)`-tangle.** -/
theorem isTangle_stationarySlab_cap : (stationarySlab capPiece).IsTangle 2 := by
  refine isTangle_of_tabLinks (stationarySlab capPiece) (Boundary.isFibOpen_tower _ _)
    (isCMDmn_stationarySlab isCMDmn_planar_cap) stCapModel stCapMk stCap_hMe
    (fun a => [3, 2, 3, 2, 3, 2, 1, 2, 3].getD a.val 0) stCap_hD fun p hp => ⟨?_, ?_⟩
  · revert p; decide
  · have hp' : p.val = 6 ∨ p.val = 1 ∨ p.val = 3 := by
      revert p hp; decide
    rcases hp' with h | h | h <;>
      obtain rfl : p = Tab.mk ⟨_, by decide⟩ := Fin.ext (n := 9) h
    · exact tabLink_of_iso tabLink_cup _ _ (tabMap [4, 5, 6, 7, 8, 1, 0, 3])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _ (tabMap [0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _ (tabMap [0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)

/-! ### Padded slabs -/

/-- **A constant planar picture over a time diagram is a tangle** if its stationary slab is. -/
theorem isTangle_constPiece {D : Cat.{0, 0}} {j k : ℕ} {s t : D} (X : Ends s t) {Y : Lvl2 j k}
    (hY : (stationarySlab Y).IsTangle 2) : (constPiece X Y).IsTangle 2 := by
  obtain ⟨c⟩ := nonempty_coarsening_constPiece X Y
  have hfo : (constPiece X Y).tower.IsFibOpen :=
    isFibOpen_unLast (isFibOpen_unLast (isFibOpen_unLast trivial))
  exact (Coarsening.isTangle_iff c (c.isEP_of_isFibOpen hfo) 2).2 hY

/-- **Padded slabs are tangles** if their bare slabs are: the cover of `isCMDmn_padSlab` by the
cup held constant, the bare slab and the cap held constant. -/
theorem isTangle_padSlab {s t : Lvl2 2 2} (X : Ends s t)
    (hcmd : (Boundary.tower (slabBoundary _ _) (padSlab X)).IsCMDmn 2)
    (hmid : (Boundary.tower (slabBoundary s t) X).IsTangle 2) :
    (Boundary.tower (slabBoundary _ _) (padSlab X)).IsTangle 2 := by
  let π := (timePos (D := Lvl2 0 0) (padSlab X)).monotone.functor
  have hmid' : ∀ (L) (_ : (timeTower (D := Lvl2 2 2) X).label ⋙ Ends.forget (mi 2) (mi 2) = L),
      (LSTower.unLast ((LSTower.unLast (⟨(timeTower (D := Lvl2 2 2) X).top,
        (timeTower (D := Lvl2 2 2) X).tower, L⟩ : LSTower pointPoset.{0} 1 (Zig Lvl1))).mapLabel
          (Ends.forget false false))).IsTangle 2 := by
    rintro _ rfl
    exact hmid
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
  obtain ⟨qL, hL⟩ := exists_lowerEmb_concatLeft' (timeTower (D := Lvl2 0 0) (padSlab X)).tower
    _ _ a₁ _ e₁
  obtain ⟨qR, hR⟩ := exists_lowerEmb_concatRight' (timeTower (D := Lvl2 0 0) (padSlab X)).tower
    _ _ a₁ _ e₁
  obtain ⟨qM, hM⟩ := exists_lowerEmb_concatLeft' (timeTower (D := Lvl2 0 0) (padSlab X)).tower
    _ _ a₂ _ e₂
  obtain ⟨qC, hC⟩ := exists_lowerEmb_concatRight' (timeTower (D := Lvl2 0 0) (padSlab X)).tower
    _ _ a₂ _ e₂
  obtain ⟨qL₃, hL₃⟩ := (qL.mapLabel (Ends.forget false false)).exists_unLast'
  obtain ⟨qM₃, hM₃⟩ := ((qM.comp qR).mapLabel (Ends.forget false false)).exists_unLast'
  obtain ⟨qC₃, hC₃⟩ := ((qC.comp qR).mapLabel (Ends.forget false false)).exists_unLast'
  refine isTangle_of_lowerEmbs _ (Boundary.isFibOpen_tower _ _) hcmd fun x => ?_
  obtain ⟨w, c⟩ := x
  by_cases h₁ : w.pt.idx.val ≤ 2 * 1
  · obtain ⟨y, hy, -, -⟩ := hL w h₁
    obtain ⟨z, hz, -⟩ := hL₃ ⟨w, c⟩ y hy
    refine ⟨_, ?_, ?_, qL₃, z, hz⟩
    · exact isFibOpen_unLast (isFibOpen_unLast (isFibOpen_unLast trivial))
    · exact isTangle_constPiece _ isTangle_stationarySlab_cup
  obtain ⟨y, hy, hyb, hyi⟩ := hR w (by change 2 * 1 ≤ _; omega)
  change y.pt.idx.val + 2 * 1 = w.pt.idx.val at hyi
  by_cases h₂ : 2 * ((π ⋙ X.zig.label ⋙ Ends.forget (mi 2) (mi 2)).obj y.base).len ≤ y.pt.idx.val
  · obtain ⟨v, hv, -, -⟩ := hC y h₂
    obtain ⟨z, hz, -⟩ := hC₃ ⟨w, c⟩ v (by change qR.toFun (qC.toFun v) = _; rw [hv, hy])
    refine ⟨_, ?_, ?_, qC₃, z, hz⟩
    · exact isFibOpen_unLast (isFibOpen_unLast (isFibOpen_unLast trivial))
    · exact isTangle_constPiece _ isTangle_stationarySlab_cap
  · obtain ⟨v, hv, -, -⟩ := hM y (by omega)
    obtain ⟨z, hz', -⟩ := hM₃ ⟨w, c⟩ v (by change qR.toFun (qM.toFun v) = _; rw [hv, hy])
    refine ⟨_, ?_, ?_, qM₃, z, hz'⟩
    · exact isFibOpen_unLast (isFibOpen_unLast (isFibOpen_unLast trivial))
    · exact hmid' _ (by rw [timeTower_label]; rfl)

/-- **The padded split slab is a tangle.** -/
theorem isTangle_splitSlab : splitSlab.IsTangle 2 :=
  isTangle_padSlab (s := strands) (t := exchange) splitCone isCMDmn_splitSlab isTangle_splitSaddle

/-- **The padded merge slab is a tangle.** -/
theorem isTangle_mergeSlab : mergeSlab.IsTangle 2 :=
  isTangle_padSlab (s := exchange) (t := strands) mergeCone isCMDmn_mergeSlab isTangle_mergeSaddle

/-! ### The movie -/

/-- **The torus movie is a `(2, 3)`-tangle** (Wei Ex 4.33, the tangle clause of
`torus_movie_example`): its four slabs are tangles, and they cover it by labelled lower
embeddings. -/
theorem isTangle_movie : movie.IsTangle 2 := by
  obtain ⟨q, hq⟩ := exists_movie_cover
  have hT : ∀ i, (movieSlab i).IsTangle 2 := by
    intro i
    match i with
    | 0 => exact isTangle_birth
    | 1 => exact isTangle_splitSlab
    | 2 => exact isTangle_mergeSlab
    | 3 => exact isTangle_death
  have hF : ∀ i, (movieSlab i).tower.IsFibOpen := by
    intro i
    match i with
    | 0 => exact Boundary.isFibOpen_tower _ _
    | 1 => exact Boundary.isFibOpen_tower _ _
    | 2 => exact Boundary.isFibOpen_tower _ _
    | 3 => exact Boundary.isFibOpen_tower _ _
  refine isTangle_of_lowerEmbs movie isFibOpen_movie isCMDmn_movie fun x => ?_
  obtain ⟨i, y, hy⟩ := hq x
  exact ⟨_, hF i, hT i, q i, y, hy⟩

/-! ### The folds -/

/-- **The cup fold is a `(2, 3)`-tangle** (Wei Ex 4.33, the fold clause): it coarsens onto the
stationary slab of the cup (`foldSlabCoarsening`), which is a tangle. -/
theorem isTangle_cupFold : cupFold.IsTangle 2 :=
  let c := foldSlabCoarsening 0 2
  (Coarsening.isTangle_iff c (c.isEP_of_isFibOpen (isFibOpen_doubleCone _)) 2).2
    isTangle_stationarySlab_cup

/-- **The cap fold is a `(2, 3)`-tangle**: it coarsens onto the stationary slab of the cap. -/
theorem isTangle_capFold : capFold.IsTangle 2 :=
  let c := foldSlabCoarsening 2 0
  (Coarsening.isTangle_iff c (c.isEP_of_isFibOpen (isFibOpen_doubleCone _)) 2).2
    isTangle_stationarySlab_cap

end Torus

end

end FCT.Truss
