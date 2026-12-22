module

public import FCT.Tangle.TorusCover

/-!
# The birth and death slabs of the torus movie are CMDs (Wei's thesis Ex 4.33)

The CMD condition is checked layer by layer, from the marked intervals up to the slabs (TT
`TorusRegularSlices.lean`, `RegularSliceTests.lean` `cellTests_over_regular`,
`TorusBirthDeath.lean`; statements only).

* **Face cells** (`LSTower.cellGood_sideIncl`, W `cellTests_over_regular` with one regular
  layer): a cell at an end of the bottom level passes the tests of an `(m + 1)`-CMD when the face
  is an `m`-CMD.  The frame ends of the fibres of a family of zigzags are its first and last
  regular positions (`Bundle.frameEnd_fibre_ofLFunctor`), so cells of planar pictures and slabs at
  their ends are face cells (`Torus.mem_range_sideIncl_planar`, `mem_range_sideIncl_slab`), and
  their faces are the end towers (`Zig.Boundary.isom_sides_tower_step`).
* **Marked intervals** with at most two marked points are `0`-CMDs (`Torus.isCMDmn_miTower_zero`,
  `_one`, `_two`).  Two marked points are two once-marked intervals joined (`Torus.mi_two`).
* **Planar pictures**: stationary pictures, planar double cones with even ends
  (`Torus.isCMDmn_planarCone`: the apex is the only marked cell at the critical height, and the
  cone is normal), and joins (`Torus.isCMDmn_planar_join`, through the join embeddings) are
  `1`-CMDs.  This covers the cup, the cap, the strands, the circle, the exchange and two circles.
* **Slabs**: a normal slab double cone between closed planar pictures that are `1`-CMDs is a
  `2`-CMD (`Torus.isCMDmn_slabCone`): at the critical time the only marked cell is the apex.  So
  **the birth and the death are `2`-CMDs** (`Torus.isCMDmn_birth`, `isCMDmn_death`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Coord Zig

/-- **The frame ends of the fibres of a family of zigzags** are their first and last regular
positions. -/
lemma Bundle.frameEnd_fibre_ofLFunctor {E : Type} [PartialOrder E] {C : Type*} [Category C]
    (L : E ⥤ Zig C) (x : E) (fe : FrameEnd) :
    (((Bundle.ofLFunctor (L ⋙ Zig.incl)).fibre x).frameEnd fe).1 =
      ⟨x, Open.reg (Zig.frameEndIdx (L.obj x).len fe)⟩ := by
  have h := OneTrussStr.Iso.map_frameEnd
    (Bundle.fibreTrussIso ((L ⋙ Zig.incl) ⋙ LTBord.forget) x) fe
  have h' := congrArg (Bundle.fibreIso ((L ⋙ Zig.incl) ⋙ LTBord.forget) x).symm
    (h.trans (Zig.frameEnd_str (L.obj x).len fe))
  exact congrArg Subtype.val (((Bundle.fibreIso _ x).symm_apply_apply _).symm.trans h')

lemma IsTransversal.cons_one {m : ℕ} {s : Fin m → Fin 2} (h : IsTransversal s) :
    IsTransversal (Fin.cons (α := fun _ => Fin 2) 1 s) := fun i => by
  rw [totalDim_cons]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · rw [Fin.cons_succ, h i, Fin.val_succ]
    simp only [Fin.isValue, Fin.val_one]
    split_ifs <;> omega

namespace LSTower

variable {B : PartOrd.{0}} [Subsingleton B]

/-- **The CMD tests at a face cell** (W `RegularFibre.cellTests_over_regular` with one regular
layer): a cell of a side in direction one passes the tests of an `(m + 1)`-CMD if the face is an
`m`-CMD. -/
theorem cellGood_sideIncl (e : FrameEnd) {k m : ℕ} (A : LSTower B (0 + 1 + (k + 1)) Bool)
    (hA : A.tower.IsFibOpen) (h : (face e (k + 1) A hA).IsCMDmn m) {x : A.top}
    (hx : x ∈ Set.range (STower.sideIncl e 0 (k + 1) A.tower hA)) : A.CellGood (m + 1) x := by
  obtain ⟨y, rfl⟩ := hx
  have hy := h.cellGood y
  refine ⟨?_, fun hl => ?_⟩
  · rw [tdimSig_sideIncl e k A hA y, isTransversal_comp_cast]
    exact hy.1.cons_one
  · rw [tdimSig_sideIncl e k A hA y, totalDim_comp_cast, totalDim_cons]
    have := hy.2 hl
    simp only [Fin.isValue, Fin.val_one]
    omega

end LSTower

namespace Torus

open LSTower

/-- **Cells of a slab at the ends of time are face cells.** -/
theorem mem_range_sideIncl_slab (e : FrameEnd) {j k : ℕ} {s t : Lvl2 j k} (X : Ends s t)
    (hA : (Boundary.tower (slabBoundary s t) X).tower.IsFibOpen)
    (x : (Boundary.tower (slabBoundary s t) X).top)
    (hx : x.base.base.pt = Open.reg (Zig.frameEndIdx X.zig.len e)) :
    x ∈ Set.range (STower.sideIncl e 0 2 (Boundary.tower (slabBoundary s t) X).tower hA) := by
  obtain ⟨⟨⟨u, a⟩, b⟩, c⟩ := x
  change a = _ at hx
  subst hx
  refine (STower.range_sideIncl _).2 ?_
  exact (Bundle.frameEnd_fibre_ofLFunctor ((Functor.const pointPoset.{0}).obj X ⋙
    Ends.forget s t) u e).symm

/-! ### Marked intervals -/

/-- **Two marked points are two once-marked intervals joined.** -/
theorem mi_two : (mi 1).join (mi 1) = mi 2 := by
  have h : ((mi 1).join (mi 1)).zig.label = (markFun_mono 2).functor :=
    CategoryTheory.Functor.ext (fun c => by
      rcases c with ⟨i⟩
      show (concatObj (markedInterval 1).zig (markedInterval 1).zig ⟨i⟩ : Bool) = markFun 2 ⟨i⟩
      revert i
      show ∀ i : Fin 5, _
      decide) (fun _ _ _ => rfl)
  change (⟨⟨2, ((mi 1).join (mi 1)).zig.label⟩, _, _⟩ : Ends (C := Cat.of Bool) false false) =
    ⟨⟨2, (markFun_mono 2).functor⟩, _, _⟩
  congr 2

lemma isTransversal_zero {n : ℕ} : IsTransversal (fun _ : Fin n => (0 : Fin 2)) := fun i => by
  simp [totalDim]

lemma totalDim_zero {n : ℕ} : totalDim (fun _ : Fin n => (0 : Fin 2)) = 0 := by
  simp [totalDim]

/-- The tower of a marked interval. -/
noncomputable abbrev miTower (k : ℕ) : LSTower pointPoset.{0} 1 Bool :=
  timeTower (D := Cat.of Bool) (markedInterval k)

/-- The once-marked interval is normal. -/
theorem isNormal_miTower_one : (miTower 1).IsNormal :=
  isNormal_of_lowerCuts _ (lowerCuts_unLast _ _ (fun _ a ha => cuts_markedInterval 1 a ha) trivial)

lemma markFun_one : ∀ i : Fin 3, markFun 1 ⟨i⟩ = true → (⟨i⟩ : Open 1) = Open.sing 0 := by
  decide

/-- **The once-marked interval is a `0`-CMD.** -/
theorem isCMDmn_miTower_one : (miTower 1).IsCMDmn 0 := by
  refine (isCMDmn_iff_cellGood 0 _).2 ⟨Nat.one_pos, fun x => ?_⟩
  obtain ⟨u, a⟩ := x
  rcases hl : ((miTower 1).label.obj ⟨u, a⟩ : Bool)
  · exact cellGood_of_unmarked _ hl
  have ha : a = Open.sing (0 : Fin 1) := by
    rcases a with ⟨i⟩
    exact markFun_one i hl
  subst ha
  let A₀ : LSTower pointPoset.{0} 0 (Cat.of (Ends (C := Cat.of Bool) false false)) :=
    ⟨pointPoset.{0}, .base, (Functor.const _).obj (mi 1)⟩
  have h₀ : IsTop (PUnit.unit : pointPoset.{0}) := fun y => (Subsingleton.elim y _).le
  have h₁ := isTop_unLast (A₀.mapLabel (Ends.forget false false)) h₀ (Open.sing (0 : Fin 1))
    Open.le_apex
  have z₁ := dimSig_unLast_eq_zero (A₀.mapLabel (Ends.forget false false)) (x := PUnit.unit)
    (fun i => i.elim0) (Open.sing_dim (0 : Fin 1))
  cases u
  refine cellGood_of_tdimSig _ ((tdimSig_eq_of_isNormal _ isNormal_miTower_one h₁).trans
    (funext z₁)) isTransversal_zero totalDim_zero.le

/-- **Two marked points are a `0`-CMD**: the two once-marked intervals cover them. -/
theorem isCMDmn_miTower_two : (miTower 2).IsCMDmn 0 := by
  obtain ⟨ql, hl⟩ := exists_lowerEmb_joinLeft (D := Cat.of Bool) (mi 1) (mi 1)
  obtain ⟨qr, hr⟩ := exists_lowerEmb_joinRight (D := Cat.of Bool) (mi 1) (mi 1)
  have key : ∀ X : Ends (C := Cat.of Bool) false false, X = (mi 1).join (mi 1) →
      (timeTower (D := Cat.of Bool) X).IsCMDmn 0 := by
    rintro _ rfl
    refine (isCMDmn_iff_cellGood 0 _).2 ⟨Nat.one_pos, fun x => ?_⟩
    by_cases h : x.pt.idx.val ≤ 2 * (mi 1).zig.len
    · obtain ⟨y, rfl, -⟩ := hl x h
      exact (ql.cellGood_iff y).2 (isCMDmn_miTower_one.cellGood y)
    · obtain ⟨y, rfl, -⟩ := hr x (by omega)
      exact (qr.cellGood_iff y).2 (isCMDmn_miTower_one.cellGood y)
  exact key _ mi_two.symm

/-- **An unmarked interval is a `0`-CMD.** -/
theorem isCMDmn_miTower_zero : (miTower 0).IsCMDmn 0 := by
  refine (isCMDmn_iff_cellGood 0 _).2 ⟨Nat.one_pos, fun x => cellGood_of_unmarked _ ?_⟩
  obtain ⟨u, ⟨i⟩⟩ := x
  change markFun 0 ⟨i⟩ = false
  revert i
  show ∀ i : Fin 1, _
  decide

/-! ### Planar pictures -/

/-- The tower of a planar picture. -/
noncomputable abbrev planar {j k : ℕ} (Y : Lvl2 j k) : LSTower pointPoset.{0} 2 Bool :=
  Boundary.tower (intervals j k) Y

lemma planar_eq {j k : ℕ} (Y : Lvl2 j k) :
    planar Y = unLast ((timeTower (D := Lvl1) Y).mapLabel (Ends.forget false false)) := rfl

/-- **Lower embeddings of time towers lift to planar pictures.** -/
theorem exists_lowerEmb_planar {j k j' k' : ℕ} {Y : Lvl2 j k} {Y' : Lvl2 j' k'}
    (q : LowerEmb (timeTower (D := Lvl1) Y) (timeTower (D := Lvl1) Y')) :
    ∃ q' : LowerEmb (planar Y) (planar Y'), ∀ w : (planar Y').top, w.base ∈ Set.range q.toFun →
      w ∈ Set.range q'.toFun :=
  (q.mapLabel (Ends.forget false false)).exists_unLast

/-- **Cells of a planar picture at its ends are face cells.** -/
theorem mem_range_sideIncl_planar (e : FrameEnd) {j k : ℕ} (Y : Lvl2 j k)
    (hA : (planar Y).tower.IsFibOpen) (x : (planar Y).top)
    (hx : x.base.pt = Open.reg (Zig.frameEndIdx Y.zig.len e)) :
    x ∈ Set.range (STower.sideIncl e 0 1 (planar Y).tower hA) := by
  obtain ⟨⟨u, a⟩, b⟩ := x
  change a = _ at hx
  subst hx
  refine (STower.range_sideIncl _).2 ?_
  exact (Bundle.frameEnd_fibre_ofLFunctor ((Functor.const pointPoset.{0}).obj Y ⋙
    Ends.forget (mi j) (mi k)) u e).symm

/-- **The CMD tests at the ends of a planar picture**: the faces are marked intervals. -/
theorem cellGood_planar_end (e : FrameEnd) {j k : ℕ} (Y : Lvl2 j k)
    (hj : (miTower j).IsCMDmn 0) (hk : (miTower k).IsCMDmn 0) (x : (planar Y).top)
    (hx : x.base.pt = Open.reg (Zig.frameEndIdx Y.zig.len e)) : (planar Y).CellGood 1 x := by
  have hA : (planar Y).tower.IsFibOpen := Boundary.isFibOpen_tower _ _
  refine cellGood_sideIncl e (k := 0) (planar Y) hA ?_ (mem_range_sideIncl_planar e Y hA x hx)
  obtain ⟨⟨c, -⟩, ⟨d, -⟩⟩ := Boundary.isom_sides_tower_step pointEnds (mi j) (mi k) Y hA
  cases e
  · exact c.isCMDmn_iff.2 hj
  · exact d.isCMDmn_iff.2 hk

/-- **A stationary planar picture** at a marked interval which is a `0`-CMD is a `1`-CMD. -/
theorem isCMDmn_planar_stationary {j : ℕ} (hj : (miTower j).IsCMDmn 0) :
    (planar (Ends.stationary (mi j))).IsCMDmn 1 :=
  (isCMDmn_iff_cellGood 1 _).2 ⟨by decide, fun x => cellGood_planar_end .lower _ hj hj x (by
    obtain ⟨⟨u, ⟨i⟩⟩, b⟩ := x
    refine Open.ext_iff'.2 ?_
    have : i.val < 2 * 0 + 1 := i.isLt
    change i.val = 0
    omega)⟩

/-- **Joins of planar pictures**: if both factors are `1`-CMDs, so is the join. -/
theorem isCMDmn_planar_join {j k l : ℕ} {Y : Lvl2 j k} {Z : Lvl2 k l} (hY : (planar Y).IsCMDmn 1)
    (hZ : (planar Z).IsCMDmn 1) : (planar (Y.join Z)).IsCMDmn 1 := by
  obtain ⟨ql, hl⟩ := exists_lowerEmb_joinLeft (D := Lvl1) Y Z
  obtain ⟨qr, hr⟩ := exists_lowerEmb_joinRight (D := Lvl1) Y Z
  obtain ⟨ql', hl'⟩ := exists_lowerEmb_planar ql
  obtain ⟨qr', hr'⟩ := exists_lowerEmb_planar qr
  refine (isCMDmn_iff_cellGood 1 _).2 ⟨by decide, fun x => ?_⟩
  by_cases h : x.base.pt.idx.val ≤ 2 * Y.zig.len
  · obtain ⟨y, hy, -⟩ := hl x.base h
    obtain ⟨z, rfl⟩ := hl' x ⟨y, hy⟩
    exact (ql'.cellGood_iff z).2 (hY.cellGood z)
  · obtain ⟨y, hy, -⟩ := hr x.base (by omega)
    obtain ⟨z, rfl⟩ := hr' x ⟨y, hy⟩
    exact (qr'.cellGood_iff z).2 (hZ.cellGood z)

/-- **The cut-change criterion for planar pictures.** -/
theorem isNormal_planar {j k : ℕ} (Y : Lvl2 j k)
    (h₁ : Y.zig.Cuts fun a => (Y.zig.label.obj a).zig.len)
    (h₂ : ∀ a, (Y.zig.label.obj a).zig.Cuts (Y.zig.label.obj a).zig.label.obj) :
    (planar Y).IsNormal := by
  rw [planar_eq]
  refine isNormal_of_lowerCuts _ (lowerCuts_unLast _ _ ?_ (lowerCuts_unLast _ _ ?_ trivial))
  · rintro ⟨_, a⟩ b hb
    exact h₂ a b hb
  · intro _ a ha
    exact h₁ a ha

/-- The planar double cone with `j` points below and `k` above. -/
noncomputable abbrev planarCone (j k : ℕ) : Lvl2 j k := (Boundary.terminal (intervals j k)).1

theorem isNormal_planarCone {j k : ℕ} (hj : j % 2 = 0) (hk : k % 2 = 0) :
    (planar (planarCone j k)).IsNormal :=
  isNormal_planar _ (parity_apex hj hk).cuts (cuts_of_allLabels _ (allLabels_apex j k))

/-- **The apex of a planar double cone**: a greatest cell, singular at both levels. -/
theorem apex_planarCone (j k : ℕ) :
    IsTop (⟨⟨PUnit.unit, Open.sing (0 : Fin 1)⟩, Open.sing (0 : Fin 1)⟩ :
        (planar (planarCone j k)).top) ∧
      ∀ i, (planar (planarCone j k)).tower.dimSig
        ⟨⟨PUnit.unit, Open.sing (0 : Fin 1)⟩, Open.sing (0 : Fin 1)⟩ i = 0 := by
  let A₀ : LSTower pointPoset.{0} 0 (Cat.of (Ends (mi j) (mi k))) :=
    ⟨pointPoset.{0}, .base, (Functor.const _).obj (planarCone j k)⟩
  let A₁ := unLast (A₀.mapLabel (Ends.forget (mi j) (mi k)))
  have h₀ : IsTop (PUnit.unit : pointPoset.{0}) := fun y => (Subsingleton.elim y _).le
  have h₁ := isTop_unLast (A₀.mapLabel (Ends.forget (mi j) (mi k))) h₀ (Open.sing (0 : Fin 1))
    Open.le_apex
  have h₂ := isTop_unLast (A₁.mapLabel (Ends.forget false false)) h₁ (Open.sing (0 : Fin 1))
    Open.le_apex
  have z₁ := dimSig_unLast_eq_zero (A₀.mapLabel (Ends.forget (mi j) (mi k))) (x := PUnit.unit)
    (fun i => i.elim0) (Open.sing_dim (0 : Fin 1))
  have z₂ := dimSig_unLast_eq_zero (A₁.mapLabel (Ends.forget false false)) z₁
    (Open.sing_dim (0 : Fin 1))
  exact ⟨h₂, z₂⟩

lemma coneObj_marked : ∀ i : Fin 3, coneObj false false true ⟨i⟩ = true →
    (⟨i⟩ : Open 1) = Open.sing 0 := by
  decide

/-- **Planar double cones are `1`-CMDs**, if their ends are even and their end intervals are
`0`-CMDs. -/
theorem isCMDmn_planarCone {j k : ℕ} (hj : j % 2 = 0) (hk : k % 2 = 0)
    (mj : (miTower j).IsCMDmn 0) (mk : (miTower k).IsCMDmn 0) :
    (planar (planarCone j k)).IsCMDmn 1 := by
  refine (isCMDmn_iff_cellGood 1 _).2 ⟨by decide, fun x => ?_⟩
  obtain ⟨⟨u, ⟨⟨_ | _ | _ | n, hi⟩⟩⟩, b⟩ := x
  · exact cellGood_planar_end .lower _ mj mk _ rfl
  · cases u
    rcases hl : ((planar (planarCone j k)).label.obj ⟨⟨PUnit.unit, ⟨⟨1, hi⟩⟩⟩, b⟩ : Bool)
    · exact cellGood_of_unmarked _ hl
    obtain ⟨⟨m, hm⟩⟩ := b
    have hb := coneObj_marked ⟨m, hm⟩ hl
    obtain rfl : m = 1 := congrArg (fun c : Open 1 => c.idx.val) hb
    obtain ⟨ht, hz⟩ := apex_planarCone j k
    exact cellGood_of_tdimSig _ ((tdimSig_eq_of_isNormal _ (isNormal_planarCone hj hk) ht).trans
      (funext hz)) isTransversal_zero (totalDim_zero.trans_le (Nat.zero_le _))
  · exact cellGood_planar_end .upper _ mj mk _ rfl
  · exfalso
    change n + 3 < 2 * 1 + 1 at hi
    omega

/-! The planar pictures of the movie are `1`-CMDs. -/

theorem isCMDmn_planar_cup : (planar cupPiece).IsCMDmn 1 :=
  isCMDmn_planarCone rfl rfl isCMDmn_miTower_zero isCMDmn_miTower_two

theorem isCMDmn_planar_cap : (planar capPiece).IsCMDmn 1 :=
  isCMDmn_planarCone rfl rfl isCMDmn_miTower_two isCMDmn_miTower_zero

theorem isCMDmn_planar_strands : (planar strands).IsCMDmn 1 :=
  isCMDmn_planar_stationary isCMDmn_miTower_two

theorem isCMDmn_planar_emptySlice : (planar emptySlice).IsCMDmn 1 :=
  isCMDmn_planar_stationary isCMDmn_miTower_zero

theorem isCMDmn_planar_circle : (planar circle).IsCMDmn 1 :=
  isCMDmn_planar_join isCMDmn_planar_cup (isCMDmn_planar_join isCMDmn_planar_strands
    isCMDmn_planar_cap)

theorem isCMDmn_planar_exchange : (planar exchange).IsCMDmn 1 :=
  isCMDmn_planar_join isCMDmn_planar_cap isCMDmn_planar_cup

theorem isCMDmn_planar_twoCircles : (planar twoCircles).IsCMDmn 1 :=
  isCMDmn_planar_join isCMDmn_planar_cup (isCMDmn_planar_join isCMDmn_planar_exchange
    isCMDmn_planar_cap)

/-! ### Slabs -/

lemma cellGood_sideIncl_three (e : FrameEnd) (A : LSTower pointPoset.{0} 3 Bool)
    (hA : A.tower.IsFibOpen) (h : (face e 2 A hA).IsCMDmn 1) {x : A.top}
    (hx : x ∈ Set.range (STower.sideIncl e 0 2 A.tower hA)) : A.CellGood 2 x :=
  cellGood_sideIncl e (k := 1) A hA h hx

/-- **The CMD tests at the ends of time of a slab**: the faces are the end pictures. -/
theorem cellGood_slab_end (e : FrameEnd) {j k : ℕ} {s t : Lvl2 j k} (X : Ends s t)
    (hs : (planar s).IsCMDmn 1) (ht : (planar t).IsCMDmn 1)
    (x : (Boundary.tower (slabBoundary s t) X).top)
    (hx : x.base.base.pt = Open.reg (Zig.frameEndIdx X.zig.len e)) :
    (Boundary.tower (slabBoundary s t) X).CellGood 2 x := by
  have hA : (Boundary.tower (slabBoundary s t) X).tower.IsFibOpen := Boundary.isFibOpen_tower _ _
  refine cellGood_sideIncl_three e _ hA ?_ (mem_range_sideIncl_slab e X hA x hx)
  obtain ⟨⟨c, -⟩, ⟨d, -⟩⟩ := Boundary.isom_sides_tower_step (intervals j k) s t X hA
  cases e
  · exact c.isCMDmn_iff.2 hs
  · exact d.isCMDmn_iff.2 ht

/-- **The apex of a slab double cone.** -/
theorem apex_slabCone {j k : ℕ} (s t : Lvl2 j k) :
    IsTop (⟨⟨⟨PUnit.unit, Open.sing (0 : Fin 1)⟩, Open.sing (0 : Fin 1)⟩, Open.sing (0 : Fin 1)⟩ :
        (Boundary.doubleCone (slabBoundary s t)).top) ∧
      ∀ i, (Boundary.doubleCone (slabBoundary s t)).tower.dimSig
        ⟨⟨⟨PUnit.unit, Open.sing (0 : Fin 1)⟩, Open.sing (0 : Fin 1)⟩, Open.sing (0 : Fin 1)⟩ i =
          0 := by
  let A₀ : LSTower pointPoset.{0} 0 (Cat.of (Ends s t)) :=
    ⟨pointPoset.{0}, .base, (Functor.const _).obj (Boundary.terminal (slabBoundary s t)).1⟩
  let A₁ := unLast (A₀.mapLabel (Ends.forget s t))
  let A₂ := unLast (A₁.mapLabel (Ends.forget (mi j) (mi k)))
  have h₀ : IsTop (PUnit.unit : pointPoset.{0}) := fun y => (Subsingleton.elim y _).le
  have h₁ := isTop_unLast (A₀.mapLabel (Ends.forget s t)) h₀ (Open.sing (0 : Fin 1)) Open.le_apex
  have h₂ := isTop_unLast (A₁.mapLabel (Ends.forget (mi j) (mi k))) h₁ (Open.sing (0 : Fin 1))
    Open.le_apex
  have h₃ := isTop_unLast (A₂.mapLabel (Ends.forget false false)) h₂ (Open.sing (0 : Fin 1))
    Open.le_apex
  have z₁ := dimSig_unLast_eq_zero (A₀.mapLabel (Ends.forget s t)) (x := PUnit.unit)
    (fun i => i.elim0) (Open.sing_dim (0 : Fin 1))
  have z₂ := dimSig_unLast_eq_zero (A₁.mapLabel (Ends.forget (mi j) (mi k))) z₁
    (Open.sing_dim (0 : Fin 1))
  have z₃ := dimSig_unLast_eq_zero (A₂.mapLabel (Ends.forget false false)) z₂
    (Open.sing_dim (0 : Fin 1))
  exact ⟨h₃, z₃⟩

lemma markFun_zero : ∀ i : Fin 1, markFun 0 ⟨i⟩ = false := by decide

/-- **Normal slab double cones between closed planar pictures are `2`-CMDs** if their ends are
`1`-CMDs: at the critical time the only marked cell is the apex. -/
theorem isCMDmn_slabCone {s t : Lvl2 0 0} (hN : (Boundary.doubleCone (slabBoundary s t)).IsNormal)
    (hs : (planar s).IsCMDmn 1) (ht : (planar t).IsCMDmn 1) :
    (Boundary.doubleCone (slabBoundary s t)).IsCMDmn 2 := by
  refine (isCMDmn_iff_cellGood 2 _).2 ⟨by decide, fun x => ?_⟩
  obtain ⟨⟨⟨u, ⟨⟨_ | _ | _ | n, hi⟩⟩⟩, b⟩, c⟩ := x
  · exact cellGood_slab_end .lower _ hs ht _ rfl
  · cases u
    obtain ⟨⟨_ | _ | _ | m, hm⟩⟩ := b
    · obtain ⟨⟨r, hr⟩⟩ := c
      exact cellGood_of_unmarked _ (markFun_zero ⟨r, hr⟩)
    · rcases hl : ((Boundary.doubleCone (slabBoundary s t)).label.obj
        ⟨⟨⟨PUnit.unit, ⟨⟨1, hi⟩⟩⟩, ⟨⟨1, hm⟩⟩⟩, c⟩ : Bool)
      · exact cellGood_of_unmarked _ hl
      obtain ⟨⟨r, hr⟩⟩ := c
      have hc := coneObj_marked ⟨r, hr⟩ hl
      obtain rfl : r = 1 := congrArg (fun c : Open 1 => c.idx.val) hc
      obtain ⟨htop, hz⟩ := apex_slabCone s t
      exact cellGood_of_tdimSig _ ((tdimSig_eq_of_isNormal _ hN htop).trans (funext hz))
        isTransversal_zero (totalDim_zero.trans_le (Nat.zero_le _))
    · obtain ⟨⟨r, hr⟩⟩ := c
      exact cellGood_of_unmarked _ (markFun_zero ⟨r, hr⟩)
    · exfalso
      change m + 3 < 2 * 1 + 1 at hm
      omega
  · exact cellGood_slab_end .upper _ hs ht _ rfl
  · exfalso
    change n + 3 < 2 * 1 + 1 at hi
    omega

/-- **The birth is a `2`-CMD.** -/
theorem isCMDmn_birth : birth.IsCMDmn 2 :=
  isCMDmn_slabCone isNormal_birth isCMDmn_planar_emptySlice isCMDmn_planar_circle

/-- **The death is a `2`-CMD.** -/
theorem isCMDmn_death : death.IsCMDmn 2 :=
  isCMDmn_slabCone isNormal_death isCMDmn_planar_circle isCMDmn_planar_emptySlice

end Torus

end FCT.Truss
