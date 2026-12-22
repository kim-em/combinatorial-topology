import Tests.Internal.EvalModel3

/-!
# 2-diagrams and 3-events in a Gray-enriched sesquicategory (K1-eval, `n = 4`)

The 3-dimensional model of `Mon` in the Gray category of the endofunctor 2-category, read in its
Gray-enriched sesquicategory (`StrictGray4`, `Gens3.toSesqui`). Event lists have the same values
there (`Gens2G.evalSeq_toSesqui`), and `assoc` applies as a 3-event in context.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory MonoidalCategory
open K1EvalMonTest K1EvalModel3Test

namespace K1EvalSesquiTest

universe v u

attribute [local instance] endofunctorMonoidalCategory

variable {C : Type u} [Category.{v} C] (T : C ⥤ C) [MonObj T]

/-- The generators of `Mon`, in the Gray-enriched sesquicategory of the Gray category. -/
abbrev monSesqui : Gens3S Mon (StrictGray4 (StrictGray (MonoidalSingleObj (C ⥤ C)))) :=
  (monModel3 T).toGens3.toSesqui

/-- Event lists have the same values in the Gray category and in its Gray-enriched
sesquicategory. -/
example (a b : Nat) (w : Word) (es : List Event) (h : seqOK Mon a b w es) :
    (monSesqui T).evalSeq a b w es h = (monModel3 T).evalSeq a b w es h :=
  Gens2G.evalSeq_toSesqui _ a b w es h

/-- The value of `assoc` applied in context. -/
example := (monSesqui T).evalEv3 (a := 0) (b := 0) (w := (diagram% Mon (f f f f)).cospans)
  (E := E) (e := (0, 1, 4)) (by decide +kernel) rfl

end K1EvalSesquiTest
