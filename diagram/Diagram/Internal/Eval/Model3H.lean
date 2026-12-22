module

public import Diagram.Internal.Eval.Resolve3H

/-!
# Diagram.Internal.Eval.Model3H — stated models in dimension 3 (PLAN §7.1 K1)

`Model3 P B`: a Gray category `B` with the generators of `P` (`Gens3`), the relations of
dimensions 1–3 as equations, and every 4-dimensional declaration `S ⇛ T` as an equation between
the values (`Gens3.evalSteps`) of the resolutions of `S` and `T` into steps, from the same
heights of the source of `S`. 3-relations, as `Model2.eq3`, are stated on resolutions into
heights. `Model2.toModel3`: a model in a strict 2-category is a model in its Gray category.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory
open scoped Bicategory

universe w₃ w₂ v u

/-! ## Models in dimension 3 -/

/-- A model in dimension 3: a Gray category, with 4-dimensional declarations (cells or relations)
and lower relations holding as equalities. A 4-dimensional declaration `S ⇛ T` asks that any
two resolutions of `S` and `T` into steps, from the same source heights, have equal values. -/
structure Model3 (P : CheckedPres) (B : Type u) [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
    extends Gens3 P B where
  /-- 1-relations are equalities of points. -/
  rel1 : ∀ i a b, bd1 P .relation i = some (a, b) → obj a = obj b
  /-- 2-relations are equalities of composites. -/
  rel2 : ∀ i (s t : Diag 1), bd2 P .relation i = some (s, t) → ∀ a b
    (hs : wEnd P a s.cospans = some b) (ht : wEnd P a t.cospans = some b), s.src.gen.id = a →
    toGens1.evalW a s.cospans b hs = toGens1.evalW a t.cospans b ht
  /-- 3-relations are equalities of 2-cells. -/
  rel3 : ∀ i (s t : Diag 2), bd3 P .relation i = some (s, t) → ∀ a b (hs hs' : List (List Event))
    (h : seqOK P a b s.src.cospans (flat hs)) (h' : seqOK P a b s.src.cospans (flat hs')),
    s.src.src.gen.id = a → heightsCode P hs = some s.cospans → heightsCode P hs' = some t.cospans →
    (hw : seqApply P s.src.cospans (flat hs') = seqApply P s.src.cospans (flat hs)) →
    toGens2G.evalSeqTo a b _ _ (flat hs) h rfl = toGens2G.evalSeqTo a b _ _ (flat hs') h' hw
  /-- 4-cells and 4-relations are equalities of 3-cells: for every resolution of the source of
  the source into heights, and of the two sides into steps (generator steps and merge cospans,
  `Eval.Resolve3H`). -/
  eq4 : ∀ k i (S T : Diag 3), bd4 P k i = some (S, T) → ∀ a b (hs : List (List Event))
    (L L' : List MStep) (hE : seqOK P a b S.src.src.cospans (flat hs))
    (h : Steps3OK P a b _ hs L) (h' : Steps3OK P a b _ hs L'), S.src.src.src.gen.id = a →
    heightsCode P hs = some S.src.cospans →
    steps3Code P L = some S.cospans → steps3Code P L' = some T.cospans →
    (hL : steps3Apply P hs L = steps3Apply P hs L') →
    toGens3.evalSteps hs hE rfl L h ≫
        eqToHom (toGens2G.evalSeqTo_congr (congrArg flat hL) _ _ _ _) =
      toGens3.evalSteps hs hE rfl L' h'


/-! ## Strict 2-categories -/

theorem eqToHom_comp_cancel {C : Type*} [Category C] {X Y Z W : C} (f : X ⟶ Y) (p : Y = Z)
    (q : Y = W) (r : W = Z) : f ≫ eqToHom p = (f ≫ eqToHom q) ≫ eqToHom r := by
  simp

/-- **A model in a strict 2-category is a model in its Gray category.** The 3-generators are
the equations `eq3` of the 2-dimensional model, and every 4-dimensional declaration holds
because 3-cells are equalities. -/
def Model2.toModel3 {P : CheckedPres} {B : Type u} [Bicategory.{w₂, v} B] [Bicategory.Strict B]
    (M : Model2 P B) : Model3 P (StrictGray B) where
  toGens2G := M.toGens2.toGray
  hom3 i d hd := ⟨by
    obtain ⟨s, t, hst, ha, hw, hes, hes'⟩ := bd3Ev?_spec P hd
    obtain ⟨a, b, w, hs, hs', es, es', rfl, rfl, ok, ok', tgt, _, _⟩ := d
    simp only at ha hw hes hes' ⊢
    subst hw
    have key := M.eq3 .cell i s t hst a b hs hs' ok ok' ha.symm hes hes' tgt.symm
    change M.toGens2.toGray.evalSeq a b _ (flat hs) ok ≫ eqToHom _ =
      M.toGens2.toGray.evalSeq a b _ (flat hs') ok' ≫ eqToHom _
    rw [Gens2.evalSeq_toGray, Gens2.evalSeq_toGray]
    change M.toGens2.evalSeq a b _ (flat hs) ok ≫ eqToHom _ =
      M.toGens2.evalSeq a b _ (flat hs') ok' ≫ eqToHom _
    rw [← key]
    exact eqToHom_comp_cancel _ _ _ _⟩
  rel1 := M.rel1
  rel2 := M.rel2
  rel3 i s t hst a b hs hs' h h' ha hes hes' hw := by
    have key := M.eq3 .relation i s t hst a b hs hs' h h' ha hes hes' hw.symm
    change M.toGens2.toGray.evalSeq a b _ (flat hs) h ≫ eqToHom _ =
      M.toGens2.toGray.evalSeq a b _ (flat hs') h' ≫ eqToHom _
    rw [Gens2.evalSeq_toGray, Gens2.evalSeq_toGray]
    change M.toGens2.evalSeq a b _ (flat hs) h ≫ eqToHom _ =
      M.toGens2.evalSeq a b _ (flat hs') h' ≫ eqToHom _
    rw [← key]
    exact eqToHom_comp_cancel _ _ _ _
  eq4 := by intros; rfl

end Diagram.Internal.Eval
