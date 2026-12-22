module

public import FCT.Tangle.TorusBirthCMD

/-!
# The padded saddles of the torus movie are CMDs (Wei's thesis Ex 4.33)

At the critical time of a padded saddle the planar picture is the cup, the saddle apex and the
cap.  The padded slab is covered, at the planar level, by three pieces (TT `TorusSaddle.lean`,
`TorusSaddleEnds.lean`, `TorusTangle.lean` `critical_tests_from_sides`; statements only):

* the cup and the cap held constant over the time diagram (`Torus.constPiece`).  These coarsen
  onto their stationary slabs (`Torus.collapse`, `nonempty_coarsening_constPiece`), whose cells
  are all face cells (`Torus.isCMDmn_stationarySlab`), so they pass the tests everywhere
  (`Torus.cellGood_constPiece`).  The strand points at the seams of the saddle lie in these
  pieces;
* the bare saddle, whose only interior marked cell at the critical time is its apex
  (`Torus.cellGood_saddle_interior`).

The labels of time towers are the labels of their time diagrams at the time position
(`Torus.timeTower_label`), and padding is a pointwise concatenation, so the pieces lower-embed
through `LSTower.exists_lowerEmb_concatLeft'` / `concatRight'` and `LowerEmb.exists_unLast'`.
**The padded split and merge slabs are `2`-CMDs** (`Torus.isCMDmn_padSlab`,
`isCMDmn_splitSlab`, `isCMDmn_mergeSlab`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Coord Zig LSTower

namespace LSTower

variable {B : PartOrd.{0}} {n : ℕ}

/-- `LowerEmb.exists_unLast`, recording the preimage in the layer below. -/
theorem LowerEmb.exists_unLast' {C : Type*} [Category C] {X X' : LSTower B n (Zig C)}
    (q : LowerEmb X X') : ∃ q' : LowerEmb (unLast X) (unLast X'),
      ∀ (w : (unLast X').top) (v : X.top), q.toFun v = w.base →
        ∃ w', q'.toFun w' = w ∧ w'.base = v := by
  obtain ⟨E, T, L⟩ := X
  obtain ⟨E', T', L'⟩ := X'
  obtain ⟨f, hf, hl⟩ := q
  change E →o E' at f
  change T.IsLowerEmbOver T' OrderHom.id f at hf
  change f.monotone.functor ⋙ L' = L at hl
  subst hl
  refine ⟨⟨(Bundle.ofLFunctorHomOver f (L' ⋙ Zig.incl)).toFun,
    hf.snoc _ (Bundle.isLowerEmb_ofLFunctorHomOver f (fun a b => (hf.le_iff a b).1)
      hf.isLowerSet_range _), Bundle.ofLFunctorHomOver_label f _⟩, ?_⟩
  rintro ⟨_, pt⟩ v rfl
  exact ⟨⟨v, pt⟩, rfl, rfl⟩

universe w

variable {E : PartOrd.{0}} {D : Type w} [Category.{w} D]

/-- `exists_lowerEmb_concatLeft`, recording the base of the preimage. -/
theorem exists_lowerEmb_concatLeft' (T : STower B n E) (F G : E ⥤ Zig D)
    (agree : F ⋙ Zig.topEnd = G ⋙ Zig.botEnd) (M : E ⥤ Zig D) (hM : concatFunctor F G agree = M) :
    ∃ q : LowerEmb (unLast ⟨E, T, F⟩) (unLast ⟨E, T, M⟩),
      ∀ w : (unLast ⟨E, T, M⟩).top, w.pt.idx.val ≤ 2 * (F.obj w.base).len →
        ∃ y, q.toFun y = w ∧ y.base = w.base ∧ y.pt.idx.val = w.pt.idx.val := by
  subst hM
  refine ⟨⟨(Bundle.concatLeftHom F G agree).toFun,
    (STower.IsLowerEmbOver.refl T).snoc _ (Bundle.isLowerEmb_concatLeftHom F G agree),
    Bundle.concatLeftHom_label F G agree⟩, ?_⟩
  rintro ⟨e, c⟩ h
  exact ⟨⟨e, leftPos c h⟩, congrArg (Bundle.Total.mk e) (Open.ext_iff'.2 rfl), rfl, rfl⟩

/-- `exists_lowerEmb_concatRight`, recording the base of the preimage. -/
theorem exists_lowerEmb_concatRight' (T : STower B n E) (F G : E ⥤ Zig D)
    (agree : F ⋙ Zig.topEnd = G ⋙ Zig.botEnd) (M : E ⥤ Zig D) (hM : concatFunctor F G agree = M) :
    ∃ q : LowerEmb (unLast ⟨E, T, G⟩) (unLast ⟨E, T, M⟩),
      ∀ w : (unLast ⟨E, T, M⟩).top, 2 * (F.obj w.base).len ≤ w.pt.idx.val →
        ∃ y, q.toFun y = w ∧ y.base = w.base ∧
          y.pt.idx.val + 2 * (F.obj w.base).len = w.pt.idx.val := by
  subst hM
  refine ⟨⟨(Bundle.concatRightHom F G agree).toFun,
    (STower.IsLowerEmbOver.refl T).snoc _ (Bundle.isLowerEmb_concatRightHom F G agree),
    Bundle.concatRightHom_label F G agree⟩, ?_⟩
  rintro ⟨e, c⟩ h
  exact ⟨⟨e, rightPos c h⟩, congrArg (Bundle.Total.mk e) (Open.ext_iff'.2 (Nat.sub_add_cancel h)),
    rfl, Nat.sub_add_cancel h⟩

end LSTower

noncomputable section

namespace Torus

variable {D : Cat.{0, 0}} {s t : D}

/-- The time position of a cell of a time tower. -/
def timePos (X : Ends s t) : (timeTower X).top →o Open X.zig.len where
  toFun e := e.pt
  monotone' := by
    rintro ⟨x, a⟩ ⟨y, b⟩ ⟨h, r⟩
    exact (Bundle.map_rel_refl _ x h a b).1 r

/-- **The label of a time tower is the label of its time diagram at the time position.** -/
theorem timeTower_label (X : Ends s t) :
    (timeTower X).label = (timePos X).monotone.functor ⋙ X.zig.label :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun e e' f => by
    obtain ⟨x, a⟩ := e
    obtain ⟨y, b⟩ := e'
    cases x
    cases y
    refine (Bundle.crossLabel_map_refl _ _ (leOfHom f).2).trans ?_
    change _ = 𝟙 _ ≫ X.zig.label.map _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl

/-- A tower with its labels replaced. -/
abbrev relabel {B : PartOrd.{0}} {n : ℕ} {C C' : Type*} [Category C] [Category C']
    (A : LSTower B n C) (L : A.top ⥤ C') : LSTower B n C' :=
  ⟨A.top, A.tower, L⟩

/-- **A constantly labelled time tower collapses** onto the one-point time tower. -/
noncomputable def collapse (X : Ends s t) {C' : Type*} [Category C'] (Y : C') {D' : Cat.{0, 0}}
    (u : D') :
    Coarsening (relabel (timeTower X) ((Functor.const _).obj Y))
      (relabel (timeTower (Ends.stationary u)) ((Functor.const _).obj Y)) where
  toFun := ⟨fun e => ⟨e.base, Open.reg (0 : Fin 1)⟩, fun a b h =>
    ⟨h.1, (Bundle.map_rel_refl _ _ _ _ _).2 le_rfl⟩⟩
  isCoarsening := by
    refine ⟨OrderHom.id, rfl, ⟨_, fun _ => rfl, fun x s t _ => OneTrussStr.fLE_refl _ _⟩, rfl, ?_⟩
    refine (Bundle.HomOver.isCoarsening_iff _).2 ⟨fun _ _ => Open.reg_dim _, fun x t ht => ?_⟩
    obtain ⟨w, b⟩ := t
    have hb : ∀ c : Open 0, c = Open.reg (0 : Fin 1) := fun c => by
      rw [Open.ext_iff']
      have := c.idx.isLt
      simp only [Open.reg_val, Fin.val_zero]
      omega
    obtain rfl : w = x := ht
    obtain rfl := hb b
    exact ⟨⟨w, Open.reg (0 : Fin (X.zig.len + 1))⟩, rfl, rfl⟩
  label := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp

lemma comp_concatFunctor {B B' : Type*} [Category B] [Category B'] {C : Type*} [Category C]
    (π : B' ⥤ B) (F G : B ⥤ Zig C) (agree : F ⋙ Zig.topEnd = G ⋙ Zig.botEnd) :
    π ⋙ concatFunctor F G agree = concatFunctor (π ⋙ F) (π ⋙ G)
      (by rw [Functor.assoc, agree]; rfl) := rfl

lemma comp_padRightFam {B' P : Type*} [Category B'] [Preorder P] {C : Type*} [Category C]
    {a b b' : C} (π : B' ⥤ P) (M : P ⥤ Ends a b) (R : Ends b b')
    (agree : (π ⋙ M ⋙ Ends.forget a b) ⋙ Zig.topEnd = (π ⋙ Ends.constFam R) ⋙ Zig.botEnd) :
    concatFunctor (π ⋙ M ⋙ Ends.forget a b) (π ⋙ Ends.constFam R) agree =
      π ⋙ Ends.padRightFam M R := rfl

/-- **The stationary slab at a planar picture which is a `1`-CMD is a `2`-CMD.** -/
theorem isCMDmn_stationarySlab {j k : ℕ} {Y : Lvl2 j k} (hY : (planar Y).IsCMDmn 1) :
    (stationarySlab Y).IsCMDmn 2 :=
  (isCMDmn_iff_cellGood 2 _).2 ⟨by decide, fun x => cellGood_slab_end .lower _ hY hY x (by
    obtain ⟨⟨⟨u, ⟨i⟩⟩, b⟩, c⟩ := x
    refine Open.ext_iff'.2 ?_
    have : i.val < 2 * 0 + 1 := i.isLt
    change i.val = 0
    omega)⟩

/-- The height-two tower of a constant planar picture over the time cells of `X`. -/
abbrev constPiece {j k : ℕ} {s t : D} (X : Ends s t) (Y : Lvl2 j k) :
    LSTower pointPoset.{0} 3 Bool :=
  unLast ((unLast (relabel (timeTower X) ((Functor.const _).obj Y.zig))).mapLabel
    (Ends.forget false false))

/-- **A constant planar picture over any time diagram coarsens onto its stationary slab.** -/
theorem nonempty_coarsening_constPiece {j k : ℕ} {s t : D} (X : Ends s t) (Y : Lvl2 j k) :
    Nonempty (Coarsening (constPiece X Y) (stationarySlab Y)) := by
  have hL : relabel (timeTower (Ends.stationary Y)) ((Functor.const _).obj Y.zig) =
      (timeTower (Ends.stationary Y)).mapLabel (Ends.forget (mi j) (mi k)) := by
    change (⟨_, _, _⟩ : LSTower pointPoset.{0} 1 _) = ⟨_, _, _⟩
    rw [timeTower_label]
    rfl
  have c := Coarsening.unLast ((Coarsening.unLast (collapse X Y.zig Y)).mapLabel
    (Ends.forget false false))
  rw [hL] at c
  exact ⟨c⟩

/-- **The CMD tests on a constant planar piece.** -/
theorem cellGood_constPiece {j k : ℕ} {s t : D} (X : Ends s t) {Y : Lvl2 j k}
    (hY : (planar Y).IsCMDmn 1) (x : (constPiece X Y).top) : (constPiece X Y).CellGood 2 x := by
  obtain ⟨c⟩ := nonempty_coarsening_constPiece X Y
  exact (c.cellGood_iff x).1 ((isCMDmn_stationarySlab hY).cellGood _)

/-- **Padded slabs are `2`-CMDs** if the cells of the slab at interior planar positions pass the
tests: the padded pictures are the cup, the picture of the slab and the cap, and the cup and cap
pieces coarsen onto their stationary slabs. -/
theorem isCMDmn_padSlab {s t : Lvl2 2 2} (X : Ends s t)
    (hmid : ∀ z : (Boundary.tower (slabBoundary s t) X).top, 0 < z.base.pt.idx.val →
      z.base.pt.idx.val < 2 * (X.zig.label.obj z.base.base.pt).zig.len →
      (Boundary.tower (slabBoundary s t) X).CellGood 2 z) :
    (Boundary.tower (slabBoundary _ _) (padSlab X)).IsCMDmn 2 := by
  let π := (timePos (D := Lvl2 0 0) (padSlab X)).monotone.functor
  have hmid' : ∀ (L) (_ : (timeTower (D := Lvl2 2 2) X).label ⋙ Ends.forget (mi 2) (mi 2) = L)
      (z : (unLast ((unLast (⟨(timeTower (D := Lvl2 2 2) X).top,
        (timeTower (D := Lvl2 2 2) X).tower, L⟩ : LSTower pointPoset.{0} 1 (Zig Lvl1))).mapLabel
          (Ends.forget false false))).top), 0 < z.base.pt.idx.val →
      z.base.pt.idx.val < 2 * (L.obj z.base.base).len →
      (unLast ((unLast (⟨(timeTower (D := Lvl2 2 2) X).top,
        (timeTower (D := Lvl2 2 2) X).tower, L⟩ : LSTower pointPoset.{0} 1 (Zig Lvl1))).mapLabel
          (Ends.forget false false))).CellGood 2 z := by
    rintro _ rfl z h₁ h₂
    exact hmid z h₁ h₂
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
  refine (isCMDmn_iff_cellGood 2 _).2 ⟨by decide, fun x => ?_⟩
  obtain ⟨w, c⟩ := x
  by_cases h₁ : w.pt.idx.val ≤ 2 * 1
  · obtain ⟨y, hy, -, -⟩ := hL w h₁
    obtain ⟨z, hz, -⟩ := hL₃ ⟨w, c⟩ y hy
    have h := (qL₃.cellGood_iff z).2 (cellGood_constPiece _ isCMDmn_planar_cup z)
    rw [hz] at h
    exact h
  obtain ⟨y, hy, hyb, hyi⟩ := hR w (by change 2 * 1 ≤ _; omega)
  change y.pt.idx.val + 2 * 1 = w.pt.idx.val at hyi
  by_cases h₂ : 2 * ((π ⋙ X.zig.label ⋙ Ends.forget (mi 2) (mi 2)).obj y.base).len ≤ y.pt.idx.val
  · obtain ⟨v, hv, -, -⟩ := hC y h₂
    obtain ⟨z, hz, -⟩ := hC₃ ⟨w, c⟩ v (by change qR.toFun (qC.toFun v) = _; rw [hv, hy])
    have h := (qC₃.cellGood_iff z).2 (cellGood_constPiece _ isCMDmn_planar_cap z)
    rw [hz] at h
    exact h
  · obtain ⟨v, hv, hvb, hvi⟩ := hM y (by omega)
    obtain ⟨z, hz', hz⟩ := hM₃ ⟨w, c⟩ v (by change qR.toFun (qM.toFun v) = _; rw [hv, hy])
    have h := (qM₃.cellGood_iff z).2 (hmid' _ (by rw [timeTower_label]; rfl) z
      (by rw [hz, hvi]; omega) (by rw [hz, hvi, hvb]; omega))
    rw [hz'] at h
    exact h

/-- **The interior cells of a normal saddle double cone pass the tests**: at the critical time
the only interior planar height is the apex of the planar picture, whose only marked cell is the
apex of the cone. -/
theorem cellGood_saddle_interior {s t : Lvl2 2 2}
    (hN : (Boundary.doubleCone (slabBoundary s t)).IsNormal)
    (hs : (planar s).IsCMDmn 1) (ht : (planar t).IsCMDmn 1)
    (z : (Boundary.doubleCone (slabBoundary s t)).top) (h₁ : 0 < z.base.pt.idx.val)
    (h₂ : z.base.pt.idx.val <
      2 * ((Boundary.terminal (slabBoundary s t)).1.zig.label.obj z.base.base.pt).zig.len) :
    (Boundary.doubleCone (slabBoundary s t)).CellGood 2 z := by
  obtain ⟨⟨⟨u, ⟨⟨_ | _ | _ | n, hi⟩⟩⟩, ⟨⟨b, hb⟩⟩⟩, c⟩ := z
  · exact cellGood_slab_end .lower _ hs ht _ rfl
  · cases u
    change 0 < b at h₁
    change b < 2 * 1 at h₂
    obtain rfl : b = 1 := by omega
    rcases hl : ((Boundary.doubleCone (slabBoundary s t)).label.obj
        ⟨⟨⟨PUnit.unit, ⟨⟨1, hi⟩⟩⟩, ⟨⟨1, hb⟩⟩⟩, c⟩ : Bool)
    · exact cellGood_of_unmarked _ hl
    obtain ⟨⟨r, hr⟩⟩ := c
    have hc := coneObj_marked ⟨r, hr⟩ hl
    obtain rfl : r = 1 := congrArg (fun c : Open 1 => c.idx.val) hc
    obtain ⟨htop, hz⟩ := apex_slabCone s t
    exact cellGood_of_tdimSig _ ((tdimSig_eq_of_isNormal _ hN htop).trans (funext hz))
      isTransversal_zero (totalDim_zero.trans_le (Nat.zero_le _))
  · exact cellGood_slab_end .upper _ hs ht _ rfl
  · exfalso
    change n + 3 < 2 * 1 + 1 at hi
    omega

/-- **The padded split slab is a `2`-CMD.** -/
theorem isCMDmn_splitSlab : splitSlab.IsCMDmn 2 :=
  isCMDmn_padSlab _ (cellGood_saddle_interior isNormal_splitSaddle isCMDmn_planar_strands
    isCMDmn_planar_exchange)

/-- **The padded merge slab is a `2`-CMD.** -/
theorem isCMDmn_mergeSlab : mergeSlab.IsCMDmn 2 :=
  isCMDmn_padSlab _ (cellGood_saddle_interior isNormal_mergeSaddle isCMDmn_planar_exchange
    isCMDmn_planar_strands)

end Torus

end

end FCT.Truss
