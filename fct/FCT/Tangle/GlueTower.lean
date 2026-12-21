module

public import FCT.Tangle.Splice
public import FCT.Tangle.Sides
public import FCT.Truss.ZIter

/-!
# Gluing classifiers and towers (Wei Def 4.5–4.6)

Two families of zigzags `F G : B ⥤ Zig D` whose ends agree, `F ⋙ topEnd = G ⋙ botEnd`,
concatenate pointwise to a family `Zig.concatFunctor F G agree : B ⥤ Zig D`: over `x` the
concatenation `F x ++ G x`, over `x ≤ y` the splice of `F (x ≤ y)` and `G (x ≤ y)` (Wei's thesis
Def 4.5; TT `StrictGluingLabelled.lean` `classifierEnd`, `stackClassifier`; statements only).

Through the classification of open towers (`OLTower.tot`, PLAN B2) this is the gluing of open
towers along a common end, and appending it to a common lower tower `S` glues towers over `S`
(Wei Def 4.6, TT `glueTower`, `glueTower_prefix`): `LSTower.glue S F G agree` is
`S.append (tot (F ++ G))`.  Its upper part is classified by `F ++ G` (`LSTower.glue_cl`).

## Main declarations

* `Zig.splice_congr`, and **`Zig.concatFunctor F G agree`** with `concatFunctor_obj` and
  `concatFunctor_map`.
* `Zig.topEnd_concat`, `Zig.botEnd_concat`: the ends of a concatenation are the outer ends.
* **`LSTower.glue S F G agree`**, the gluing of `C`-labelled towers above a common lower tower
  `S` of height `k`, at height `k + (j + 1)`, with `LSTower.glueUpper` and `LSTower.glue_cl`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Coord

universe w u₁ v₁

namespace Zig

variable {C : Type u₁} [Category.{v₁} C]

open Hom

/-! ### Splices depend only on the maps -/

lemma splice_congr {X Y X' Y' : Zig C} {s : X.reg (Fin.last X.len) = Y.reg 0}
    {s' : X'.reg (Fin.last X'.len) = Y'.reg 0} {f₁ f₂ : X ⟶ X'} {g₁ g₂ : Y ⟶ Y'} (hf : f₁ = f₂)
    (hg : g₁ = g₂) (h₁ : topSlice f₁ ≫ eqToHom s' = eqToHom s ≫ botSlice g₁)
    (h₂ : topSlice f₂ ≫ eqToHom s' = eqToHom s ≫ botSlice g₂) :
    splice f₁ g₁ s s' h₁ = splice f₂ g₂ s s' h₂ := by
  subst hf hg
  rfl

/-! ### The ends of a concatenation -/

/-- The last regular element of a concatenation is that of the right zigzag. -/
lemma topEnd_concat (X Y : Zig C) (s : X.reg (Fin.last X.len) = Y.reg 0) :
    topEnd.obj (concat X Y s) = topEnd.obj Y := by
  change concatObj X Y _ = _
  rw [concatObj_right X Y s _ (by simp only [Open.reg_val, Fin.val_last]; omega)]
  exact congrArg Y.label.obj (Open.ext_iff'.2 (by
    simp only [rightPos, Open.reg_val, Fin.val_last]; omega))

/-- The first regular element of a concatenation is that of the left zigzag. -/
lemma botEnd_concat (X Y : Zig C) (s : X.reg (Fin.last X.len) = Y.reg 0) :
    botEnd.obj (concat X Y s) = botEnd.obj X := by
  exact Functor.congr_obj (concat_left X Y s) (Open.reg 0)

/-! ### Pointwise concatenation of families of zigzags -/

variable {B : Type*} [Category B] (F G : B ⥤ Zig C) (agree : F ⋙ topEnd = G ⋙ botEnd)
include agree

/-- The seam of the pointwise concatenation. -/
lemma concatSeam (x : B) : (F.obj x).reg (Fin.last _) = (G.obj x).reg 0 :=
  Functor.congr_obj agree x

/-- The end slices of `F` and `G` agree under the seams. -/
lemma concatSeam_map {x y : B} (h : x ⟶ y) :
    topSlice (F.map h) ≫ eqToHom (concatSeam F G agree y) =
      eqToHom (concatSeam F G agree x) ≫ botSlice (G.map h) := by
  have := Functor.congr_hom agree h
  change topSlice (F.map h) = eqToHom (concatSeam F G agree x) ≫ botSlice (G.map h) ≫
    eqToHom (concatSeam F G agree y).symm at this
  rw [this]
  simp

/-- **The pointwise concatenation of two families of zigzags with agreeing ends** (Wei
`stackClassifier`): over `x` the concatenation `F x ++ G x`, over an arrow the splice. -/
noncomputable def concatFunctor : B ⥤ Zig C where
  obj x := concat (F.obj x) (G.obj x) (concatSeam F G agree x)
  map h := splice (F.map h) (G.map h) _ _ (concatSeam_map F G agree h)
  map_id x := by
    rw [splice_congr (F.map_id x) (G.map_id x) _ (by rw [topSlice_id, botSlice_id]; simp)]
    exact splice_id _
  map_comp {x y z} h k := by
    rw [splice_congr (F.map_comp h k) (G.map_comp h k) _ (by
      rw [topSlice_comp, botSlice_comp, Category.assoc, concatSeam_map F G agree,
        ← Category.assoc, concatSeam_map F G agree, Category.assoc])]
    exact (splice_comp _ _ _ _ _ _ _ _ _).symm

lemma concatFunctor_obj (x : B) :
    (concatFunctor F G agree).obj x = concat (F.obj x) (G.obj x) (concatSeam F G agree x) := rfl

lemma concatFunctor_map {x y : B} (h : x ⟶ y) :
    (concatFunctor F G agree).map h = splice (F.map h) (G.map h) _ _ (concatSeam_map F G agree h) :=
  rfl

end Zig

/-! ### Gluing towers above a common lower tower -/

namespace LSTower

variable {C : Type w} [Category.{w} C] {B : PartOrd.{0}} {k j : ℕ} {E : PartOrd.{0}}
  (S : STower B k E) (F G : E ⥤ ZIter (j + 1) C)
  (agree : (F ⋙ Zig.topEnd : E ⥤ ZIter j C) = G ⋙ Zig.botEnd)
include agree

/-- The glued upper tower: the open tower classified by the pointwise concatenation. -/
noncomputable def glueUpper : OLTower (j + 1) E C :=
  OLTower.tot (j + 1) (Zig.concatFunctor (C := ZIter j C) F G agree)

/-- **The gluing of towers above a common lower tower** (Wei Def 4.6, `glueTower`): the lower
tower `S` followed by the open tower classified by `F ++ G`. -/
noncomputable def glue : LSTower B (k + (j + 1)) C :=
  ⟨_, S.append (glueUpper F G agree).tower.toSnoc, (glueUpper F G agree).label⟩

/-- The glued tower is `S` followed by the glued upper tower (Wei `glueTower_prefix`). -/
lemma glue_tower : (glue S F G agree).tower = S.append (glueUpper F G agree).tower.toSnoc := rfl

/-- **The glued upper tower is classified by the concatenation** of the two classifiers. -/
noncomputable def glue_cl :
    OLTower.cl (j + 1) (glueUpper F G agree) ≅ Zig.concatFunctor (C := ZIter j C) F G agree :=
  OLTower.clTot (j + 1) _

end LSTower

end FCT.Truss
