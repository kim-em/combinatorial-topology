module

public import FCT.Tangle.Recognition
public import FCT.Tangle.GlueTower

/-!
# The pieces of the torus movie (Wei's thesis Ex 4.33)

The torus movie of Wei's thesis Ex 4.33 (TT `TorusMoviePieces.lean`, `TorusAssembly.lean`;
statements only) as native towers over the point, read through the fixed-boundary categories of
Def 4.20 and the double cones of Constr 4.21.

* Level one: the `k`-times marked interval `Zig.markedInterval k : Ends false false` over `Bool`,
  with its singular heights marked.  The apex of every planar double cone is `mi 1`
  (`Torus.apex_pointEnds`, W `one_marked_interval`).
* Level two (planar pictures): the cup and the cap, the double cones of `intervals 0 2` and
  `intervals 2 0` (Ex 4.29); the stationary strands; the circle `cup ++ strands ++ cap`, the
  exchange `cap ++ cup` and two circles `cup ++ exchange ++ cap`, glued by `Zig.Ends.join`.
* Level three: the birth, death, split and merge double cones, and the cup and cap folds (the
  double cones from the cup and from the cap to itself).
* The movie (`Torus.movie`): the time diagram birth, split, merge, death, the two saddles padded
  by the cup and the cap (`Zig.Ends.padLeft`, `padRight`, built on `Zig.concatFunctor`).  The
  circle carries the stationary strands, so the padded ends of the saddles are literally the
  circle and two circles, and the four slabs join without transport.
* Fibrewise openness of all pieces, and their sides up to `Isom` (`Zig.Boundary.isom_sides_tower_step`,
  W `tower_fixed_sides`), including the cup and cap sides of Ex 4.4.

Supporting API: the end slices of splices (`Zig.botSlice_splice`, `topSlice_splice`) and of
pointwise concatenations (`Zig.concatFunctor_botEnd`, `concatFunctor_topEnd`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Coord

namespace Zig

universe u₁ v₁

variable {C : Type u₁} [Category.{v₁} C]

/-- Joining zigzags with fixed ends along their common end. -/
noncomputable def Ends.join {s t u : C} (X : Ends s t) (Y : Ends t u) : Ends s u where
  zig := concat X.zig Y.zig (X.top.trans Y.bot.symm)
  bot := (botEnd_concat X.zig Y.zig _).trans X.bot
  top := (topEnd_concat X.zig Y.zig _).trans Y.top

/-- The stationary zigzag at `s`: no singular heights. -/
def Ends.stationary (s : C) : Ends s s where
  zig := ⟨0, (Functor.const _).obj s⟩
  bot := rfl
  top := rfl

/-- Marking of `Open k`: singular positions. -/
def markFun (k : ℕ) (c : Open k) : Bool := decide (c.idx.val % 2 = 1)

lemma markFun_mono (k : ℕ) : Monotone (markFun k) := by
  intro c d h
  rcases Open.le_iff.1 h with h | ⟨h0, h | h⟩
  · simp [markFun, h]
  · simp [markFun, h0]
  · simp [markFun, h0]

/-- **The `k`-times marked interval**: the open 1-truss with `k` singular heights, its singular
heights marked. -/
def markedInterval (k : ℕ) : Ends (C := Cat.of Bool) false false where
  zig := ⟨k, (markFun_mono k).functor⟩
  bot := by
    show markFun k (Open.reg 0) = false
    simp [markFun, Open.reg]
  top := by
    show markFun k (Open.reg (Fin.last k)) = false
    simp [markFun, Open.reg]

/-! ### End slices of splices -/

section SpliceEnds

open Hom

lemma crossLabel_congr_pos {T S : Type*} [PartialOrder T] [PartialOrder S] {X₀ : OneTrussStr T}
    {Y₀ : OneTrussStr S} {B : Bordism X₀ Y₀} {L : T ⥤ C} {L' : S ⥤ C} (F : LBordism B L L')
    {a a' : T} {b b' : S} (ea : a = a') (eb : b = b') (h : B.rel a b) (h' : B.rel a' b') :
    F.crossLabel h = eqToHom (congrArg L.obj ea) ≫ F.crossLabel h' ≫
      eqToHom (congrArg L'.obj eb).symm := by
  subst ea eb; simp

variable {X Y X' Y' : Zig C} (f : X ⟶ X') (g : Y ⟶ Y') (s : X.reg (Fin.last X.len) = Y.reg 0)
  (s' : X'.reg (Fin.last X'.len) = Y'.reg 0)
  (hfg : topSlice f ≫ eqToHom s' = eqToHom s ≫ botSlice g)

/-- The bottom slice of a splice is that of its left map. -/
lemma botSlice_splice :
    botSlice (splice f g s s' hfg) = eqToHom (botEnd_concat X Y s) ≫ botSlice f ≫
      eqToHom (botEnd_concat X' Y' s').symm :=
  splice_crossLabel_left f g s s' hfg (rel_bot f) _

/-- The top slice of a splice is that of its right map. -/
lemma topSlice_splice :
    topSlice (splice f g s s' hfg) = eqToHom (topEnd_concat X Y s) ≫ topSlice g ≫
      eqToHom (topEnd_concat X' Y' s').symm := by
  have ea : (Open.reg (Fin.last (X.len + Y.len)) : Open (X.len + Y.len)) =
      rightIncl X.len Y.len (Open.reg (Fin.last Y.len)) :=
    Open.ext_iff'.2 (by
      show 2 * (X.len + Y.len) = (Open.reg (Fin.last Y.len)).idx.val + 2 * X.len
      simp only [Open.reg_val, Fin.val_last]; omega)
  have eb : (Open.reg (Fin.last (X'.len + Y'.len)) : Open (X'.len + Y'.len)) =
      rightIncl X'.len Y'.len (Open.reg (Fin.last Y'.len)) :=
    Open.ext_iff'.2 (by
      show 2 * (X'.len + Y'.len) = (Open.reg (Fin.last Y'.len)).idx.val + 2 * X'.len
      simp only [Open.reg_val, Fin.val_last]; omega)
  have h' : (bord (splice f g s s' hfg)).rel (rightIncl _ _ (Open.reg (Fin.last Y.len)))
      (rightIncl _ _ (Open.reg (Fin.last Y'.len))) := ea ▸ eb ▸ rel_top _
  rw [topSlice, crossLabel_congr_pos _ ea eb _ h', splice_crossLabel_right f g s s' hfg (rel_top g) h']
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rfl

end SpliceEnds

/-! ### Ends of pointwise concatenations, and padding -/

open Hom

section Pad

variable {B : Type*} [Category B] (F G : B ⥤ Zig C) (agree : F ⋙ topEnd = G ⋙ botEnd)

/-- The lower end of a pointwise concatenation is that of the left family. -/
theorem concatFunctor_botEnd : concatFunctor F G agree ⋙ botEnd = F ⋙ botEnd :=
  CategoryTheory.Functor.ext (fun x => botEnd_concat (F.obj x) (G.obj x) (concatSeam F G agree x))
    fun _ _ h => by
      change botSlice ((concatFunctor F G agree).map h) = _
      exact botSlice_splice (F.map h) (G.map h) _ _ _

/-- The upper end of a pointwise concatenation is that of the right family. -/
theorem concatFunctor_topEnd : concatFunctor F G agree ⋙ topEnd = G ⋙ topEnd :=
  CategoryTheory.Functor.ext (fun x => topEnd_concat (F.obj x) (G.obj x) (concatSeam F G agree x))
    fun _ _ h => by
      change topSlice ((concatFunctor F G agree).map h) = _
      exact topSlice_splice (F.map h) (G.map h) _ _ _

end Pad

lemma isLocConst_of_eq_const {P : Type*} [Preorder P] {D : Type*} [Category D] {F : P ⥤ D}
    {d : D} (h : F = (Functor.const P).obj d) : LSTower.IsLocConst F := by
  subst h
  exact fun a b _ => ⟨rfl, by simp⟩

namespace Ends

variable {P : Type*} [Preorder P] {a a' b b' : C}

lemma comp_forget_botEnd (M : P ⥤ Ends a b) :
    M ⋙ forget a b ⋙ botEnd = (Functor.const P).obj a :=
  comp_forget_endFun_lower M

lemma comp_forget_topEnd (M : P ⥤ Ends a b) :
    M ⋙ forget a b ⋙ topEnd = (Functor.const P).obj b :=
  comp_forget_endFun_upper M

/-- The constant family at a zigzag with fixed ends. -/
noncomputable def constFam (L : Ends a b) : P ⥤ Zig C := (Functor.const P).obj L.zig

lemma constFam_botEnd (L : Ends a b) : constFam (P := P) L ⋙ botEnd = (Functor.const P).obj a :=
  CategoryTheory.Functor.ext (fun _ => L.bot) fun _ _ _ => by
    change botSlice (𝟙 L.zig) = eqToHom L.bot ≫ 𝟙 a ≫ eqToHom L.bot.symm
    rw [botSlice_id]; simp

lemma constFam_topEnd (L : Ends a b) : constFam (P := P) L ⋙ topEnd = (Functor.const P).obj b :=
  CategoryTheory.Functor.ext (fun _ => L.top) fun _ _ _ => by
    change topSlice (𝟙 L.zig) = eqToHom L.top ≫ 𝟙 b ≫ eqToHom L.top.symm
    rw [topSlice_id]; simp

/-- Padding a family on the left by a fixed zigzag. -/
noncomputable def padLeftFam (L : Ends a' a) (M : P ⥤ Ends a b) : P ⥤ Zig C :=
  concatFunctor (constFam L) (M ⋙ forget a b)
    ((constFam_topEnd L).trans (comp_forget_botEnd M).symm)

/-- **Padding a family of zigzags with fixed ends** on the left by `L`: the family `L ++ M x`. -/
noncomputable def padLeft (L : Ends a' a) (M : P ⥤ Ends a b) : P ⥤ Ends a' b :=
  lift (padLeftFam L M) (fun _ => (botEnd_concat _ _ _).trans L.bot)
    (fun x => (topEnd_concat _ _ _).trans (M.obj x).top)
    (isLocConst_of_eq_const ((concatFunctor_botEnd _ _ _).trans (constFam_botEnd L)))
    (isLocConst_of_eq_const ((concatFunctor_topEnd _ _ _).trans (comp_forget_topEnd M)))

/-- Padding on the right by a fixed zigzag. -/
noncomputable def padRightFam (M : P ⥤ Ends a b) (R : Ends b b') : P ⥤ Zig C :=
  concatFunctor (M ⋙ forget a b) (constFam R)
    ((comp_forget_topEnd M).trans (constFam_botEnd R).symm)

/-- **Padding on the right** by `R`: the family `M x ++ R`. -/
noncomputable def padRight (M : P ⥤ Ends a b) (R : Ends b b') : P ⥤ Ends a b' :=
  lift (padRightFam M R) (fun x => (botEnd_concat _ _ _).trans (M.obj x).bot)
    (fun _ => (topEnd_concat _ _ _).trans R.top)
    (isLocConst_of_eq_const ((concatFunctor_botEnd _ _ _).trans (comp_forget_botEnd M)))
    (isLocConst_of_eq_const ((concatFunctor_topEnd _ _ _).trans (constFam_topEnd R)))

lemma padLeft_obj (L : Ends a' a) (M : P ⥤ Ends a b) (x : P) :
    (padLeft L M).obj x = L.join (M.obj x) := rfl

lemma padRight_obj (M : P ⥤ Ends a b) (R : Ends b b') (x : P) :
    (padRight M R).obj x = (M.obj x).join R := rfl

end Ends

end Zig

/-! ### Fibrewise openness and sides of specified towers -/

namespace Zig.Boundary

open LSTower

variable {n : ℕ} {D : Cat.{0, 0}}

/-- Specified towers are fibrewise open. -/
theorem isFibOpen_tower (B : Boundary n D) (X : D) : (tower B X).tower.IsFibOpen :=
  Spec.isFibOpen_tot _ _

/-- **The sides of a specified tower** are the towers of its ends (W `tower_fixed_sides`):
the source of the tower of `X : Ends s t` is the tower of `s`, its target the tower of `t`. -/
theorem isom_sides_tower_step (B : Boundary n D) (s t : D) (X : Ends s t)
    (hA : ((tower (.step B s t) X).castHeight (Nat.add_comm n 1)).tower.IsFibOpen) :
    Isom ((source _ hA).castHeight (Nat.zero_add n)) (tower B s) ∧
      Isom ((target _ hA).castHeight (Nat.zero_add n)) (tower B t) :=
  have h := (objects_iff B s t _ hA).2
    ⟨X, Isom.refl _, fun _ hY => tower_injective _ (isom_of_castHeight _ hY)⟩
  ⟨h.2.1, h.2.2⟩

end Zig.Boundary

/-! ### The pieces of the torus movie -/

noncomputable section

namespace Torus

open Zig Zig.Ends

/-- Level one: marked intervals, objects of `Ends false false` over `Bool`. -/
abbrev Lvl1 : Cat.{0, 0} := Cat.of (Ends (C := Cat.of Bool) false false)

/-- The `k`-times marked interval as an object of level one. -/
abbrev mi (k : ℕ) : Lvl1 := markedInterval k

/-- Level two with ends `j` and `k` marked points: planar pictures. -/
abbrev Lvl2 (j k : ℕ) : Cat.{0, 0} := Cat.of (Ends (C := Lvl1) (mi j) (mi k))

/-- The boundary condition of two empty points (Wei `pointEnds`). -/
abbrev pointEnds : Boundary 1 Lvl1 := .step .point false false

/-- The boundary condition of a planar picture with `j` points below and `k` above (Wei
`boundary j k`). -/
abbrev intervals (j k : ℕ) : Boundary 2 (Lvl2 j k) := pointEnds.step (mi j) (mi k)

/-- **The cup** (Wei Ex 4.29): the double cone with no point below and two above. -/
noncomputable abbrev cupPiece : Lvl2 0 2 := (Boundary.terminal (intervals 0 2)).1

/-- **The cap**: the double cone with two points below and none above. -/
noncomputable abbrev capPiece : Lvl2 2 0 := (Boundary.terminal (intervals 2 0)).1

/-- The empty planar picture (stationary at the empty interval). -/
abbrev emptySlice : Lvl2 0 0 := stationary (mi 0)

/-- The stationary pair of strands. -/
abbrev strands : Lvl2 2 2 := stationary (mi 2)

/-- **The circle**: the cup, the two strands, the cap. -/
noncomputable abbrev circle : Lvl2 0 0 := cupPiece.join (strands.join capPiece)

/-- **The exchange**: the cap followed by the cup, the planar picture at the end of a saddle. -/
noncomputable abbrev exchange : Lvl2 2 2 := capPiece.join cupPiece

/-- **Two circles**: the cup, the exchange, the cap. -/
noncomputable abbrev twoCircles : Lvl2 0 0 := cupPiece.join (exchange.join capPiece)

/-- The boundary of a movie slab from `s` to `t` (planar pictures with `j` and `k` end points). -/
abbrev slabBoundary {j k : ℕ} (s t : Lvl2 j k) : Boundary 3 (Cat.of (Ends s t)) :=
  (intervals j k).step s t

/-! The four critical double cones and the two folds. -/

/-- **The birth** of a circle. -/
noncomputable abbrev birth : LSTower pointPoset.{0} 3 Bool :=
  Boundary.doubleCone (slabBoundary emptySlice circle)

/-- **The death** of a circle. -/
noncomputable abbrev death : LSTower pointPoset.{0} 3 Bool :=
  Boundary.doubleCone (slabBoundary circle emptySlice)

/-- **The split saddle**: two strands become the exchange. -/
noncomputable abbrev splitSaddle : LSTower pointPoset.{0} 3 Bool :=
  Boundary.doubleCone (slabBoundary strands exchange)

/-- **The merge saddle**: the exchange becomes two strands. -/
noncomputable abbrev mergeSaddle : LSTower pointPoset.{0} 3 Bool :=
  Boundary.doubleCone (slabBoundary exchange strands)

/-- **The cup fold**: the double cone from the cup to itself. -/
noncomputable abbrev cupFold : LSTower pointPoset.{0} 3 Bool :=
  Boundary.doubleCone (slabBoundary cupPiece cupPiece)

/-- **The cap fold**: the double cone from the cap to itself. -/
noncomputable abbrev capFold : LSTower pointPoset.{0} 3 Bool :=
  Boundary.doubleCone (slabBoundary capPiece capPiece)

/-! The movie: the four critical cones, padded to planar pictures with empty ends. -/

/-- Padding a slab of planar pictures with two end points by the cup and the cap. -/
noncomputable def padSlab {s t : Lvl2 2 2} (X : Ends s t) :
    Ends (C := Lvl2 0 0) (cupPiece.join (s.join capPiece)) (cupPiece.join (t.join capPiece)) where
  zig := ⟨X.zig.len, padLeft cupPiece (padRight X.zig.label capPiece)⟩
  bot := by
    show cupPiece.join ((X.zig.reg 0).join capPiece) = _
    rw [X.bot]
  top := by
    show cupPiece.join ((X.zig.reg (Fin.last X.zig.len)).join capPiece) = _
    rw [X.top]

/-- The time diagram of the birth. -/
noncomputable abbrev birthDiagram : Ends (C := Lvl2 0 0) emptySlice circle :=
  (Boundary.terminal (slabBoundary emptySlice circle)).1

/-- The time diagram of the split: the padded split saddle. -/
noncomputable abbrev splitDiagram : Ends (C := Lvl2 0 0) circle twoCircles :=
  padSlab (Boundary.terminal (slabBoundary strands exchange)).1

/-- The time diagram of the merge: the padded merge saddle. -/
noncomputable abbrev mergeDiagram : Ends (C := Lvl2 0 0) twoCircles circle :=
  padSlab (Boundary.terminal (slabBoundary exchange strands)).1

/-- The time diagram of the death. -/
noncomputable abbrev deathDiagram : Ends (C := Lvl2 0 0) circle emptySlice :=
  (Boundary.terminal (slabBoundary circle emptySlice)).1

/-- **The time diagram of the torus movie** (Wei's thesis Ex 4.33): birth, split, merge, death. -/
noncomputable def movieDiagram : Ends (C := Lvl2 0 0) emptySlice emptySlice :=
  ((birthDiagram.join splitDiagram).join mergeDiagram).join deathDiagram

/-- **The torus movie** (Wei's thesis Ex 4.33): the Boolean tower of height three over the point
specified by the time diagram. -/
noncomputable def movie : LSTower pointPoset.{0} 3 Bool :=
  Boundary.tower (slabBoundary emptySlice emptySlice) movieDiagram

/-- **The once-marked interval is the double cone of two empty points** (W
`one_marked_interval`): the apex of every planar double cone is `mi 1`. -/
theorem apex_pointEnds : (Boundary.terminal pointEnds).1 = mi 1 := by
  have h : coneLabel (C := Cat.of Bool) (V := true) false false Boundary.isTerminalTrue =
      (markFun_mono 1).functor :=
    CategoryTheory.Functor.ext (fun c => by
      rcases c with ⟨i⟩
      show coneObj false false true ⟨i⟩ = markFun 1 ⟨i⟩
      revert i
      decide) (fun _ _ _ => Subsingleton.elim _ _)
  change Zig.cone _ _ _ = markedInterval 1
  unfold Zig.cone markedInterval
  congr 1
  change (⟨1, coneLabel (C := Cat.of Bool) (V := true) false false Boundary.isTerminalTrue⟩ :
    Zig (Cat.of Bool)) = _
  rw [h]

/-- The movie has four critical times. -/
theorem movieDiagram_len : movieDiagram.zig.len = 4 := rfl

/-- The circle consists of two critical heights. -/
theorem circle_len : circle.zig.len = 2 := rfl

/-- Two circles consist of four critical heights. -/
theorem twoCircles_len : twoCircles.zig.len = 4 := rfl

/-! ### Fibrewise openness and sides -/

open LSTower

theorem isFibOpen_movie : movie.tower.IsFibOpen := Boundary.isFibOpen_tower _ _

theorem isFibOpen_doubleCone {N : ℕ} {D : Cat.{0, 0}} (B : Boundary N D) :
    (Boundary.doubleCone B).tower.IsFibOpen := Boundary.isFibOpen_tower _ _

/-- The sides of a double cone with prescribed ends `s`, `t` are the towers of `s` and `t`. -/
theorem isom_sides_doubleCone {N : ℕ} {D : Cat.{0, 0}} (B : Boundary N D) (s t : D)
    (hA : ((Boundary.doubleCone (.step B s t)).castHeight (Nat.add_comm N 1)).tower.IsFibOpen) :
    Isom ((source _ hA).castHeight (Nat.zero_add N)) (Boundary.tower B s) ∧
      Isom ((target _ hA).castHeight (Nat.zero_add N)) (Boundary.tower B t) :=
  Boundary.isom_sides_tower_step B s t _ hA

/-- **Sides of the cup** (Wei Ex 4.4): no point below, two points above. -/
theorem isom_sides_cup
    (hA : ((Boundary.doubleCone (intervals 0 2)).castHeight (Nat.add_comm 1 1)).tower.IsFibOpen) :
    Isom ((source _ hA).castHeight (Nat.zero_add 1)) (Boundary.tower pointEnds (mi 0)) ∧
      Isom ((target _ hA).castHeight (Nat.zero_add 1)) (Boundary.tower pointEnds (mi 2)) :=
  isom_sides_doubleCone pointEnds _ _ hA

/-- **Sides of the cap** (Wei Ex 4.4): two points below, none above. -/
theorem isom_sides_cap
    (hA : ((Boundary.doubleCone (intervals 2 0)).castHeight (Nat.add_comm 1 1)).tower.IsFibOpen) :
    Isom ((source _ hA).castHeight (Nat.zero_add 1)) (Boundary.tower pointEnds (mi 2)) ∧
      Isom ((target _ hA).castHeight (Nat.zero_add 1)) (Boundary.tower pointEnds (mi 0)) :=
  isom_sides_doubleCone pointEnds _ _ hA

/-- **Sides of the birth**: the empty picture below, the circle above. -/
theorem isom_sides_birth
    (hA : (birth.castHeight (Nat.add_comm 2 1)).tower.IsFibOpen) :
    Isom ((source _ hA).castHeight (Nat.zero_add 2)) (Boundary.tower (intervals 0 0) emptySlice) ∧
      Isom ((target _ hA).castHeight (Nat.zero_add 2)) (Boundary.tower (intervals 0 0) circle) :=
  isom_sides_doubleCone (intervals 0 0) _ _ hA

/-- **Sides of the split**: two strands below, the exchange above. -/
theorem isom_sides_splitSaddle
    (hA : (splitSaddle.castHeight (Nat.add_comm 2 1)).tower.IsFibOpen) :
    Isom ((source _ hA).castHeight (Nat.zero_add 2)) (Boundary.tower (intervals 2 2) strands) ∧
      Isom ((target _ hA).castHeight (Nat.zero_add 2)) (Boundary.tower (intervals 2 2) exchange) :=
  isom_sides_doubleCone (intervals 2 2) _ _ hA

/-- **Sides of the movie**: empty below and above. -/
theorem isom_sides_movie
    (hA : (movie.castHeight (Nat.add_comm 2 1)).tower.IsFibOpen) :
    Isom ((source _ hA).castHeight (Nat.zero_add 2)) (Boundary.tower (intervals 0 0) emptySlice) ∧
      Isom ((target _ hA).castHeight (Nat.zero_add 2)) (Boundary.tower (intervals 0 0) emptySlice) :=
  Boundary.isom_sides_tower_step (intervals 0 0) _ _ _ hA

end Torus

end

end FCT.Truss
