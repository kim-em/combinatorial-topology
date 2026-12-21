import Tests.Internal.Eval

/-!
# Stated models in dimension 3 (K1-eval)

The internal monoid `Mon` has the 3-generators `assoc`, `lunit` and `runit`. Their declared
boundaries read as event lists (`bd3Ev?`). `assoc` applies as a 3-event inside a larger event
list: here, at letter offset 1, on the first two of three multiplications (`ev3OK`,
`ev3Apply`, `ev3Code`).

Its 2-dimensional model in the endofunctor 2-category gives a 3-dimensional model in the Gray
category of a strict 2-category, with equalities as 3-cells (`Model2.toModel3`). Evaluation of
event lists agrees there (`Gens2.evalSeq_toGray`). A 3-dimensional model must prove its
4-dimensional declarations (`Fields missing: eq4`).
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory MonoidalCategory
open K1EvalMonTest

namespace K1EvalModel3Test

/-- The declared boundary of `assoc`: `m` twice at offset `0`, and `m` at `1` then at `0`. -/
example : (bd3Ev? Mon 4).map (fun d => (d.a, d.b, d.es, d.es')) =
    some (0, 0, [(0, 2), (0, 2)], [(1, 2), (0, 2)]) := by decide +kernel

/-- `lunit` and `runit` have empty target event lists. -/
example : (bd3Ev? Mon 5).map (fun d => (d.es, d.es')) = some ([(0, 3), (0, 2)], []) := by
  decide +kernel
example : (bd3Ev? Mon 6).map (fun d => (d.es, d.es')) = some ([(1, 3), (0, 2)], []) := by
  decide +kernel

/-- `m` on `f f f f` at offset `1`, again at `1`, then at `0`. -/
def E : List Event := [(1, 2), (1, 2), (0, 2)]

/-- `assoc` on the first two events, shifted by one letter. -/
example : ev3OK Mon 0 0 (diagram% Mon (f f f f)).cospans E (0, 1, 4) := by decide +kernel
example : ev3Apply Mon E (0, 1, 4) = [(2, 2), (1, 2), (0, 2)] := by decide +kernel
example : (ev3Code Mon (0, 1, 4)).isSome := by decide +kernel

/-- `assoc` does not apply at offset `0` here: the events there are not its source. -/
example : ¬ ev3OK Mon 0 0 (diagram% Mon (f f f f)).cospans E (0, 0, 4) := by decide +kernel

/-- Two 3-events in sequence on `f f f f f f`: `assoc` on the first two events, then on the
last two (shifted by one letter). -/
example : seq3OK Mon 0 0 (diagram% Mon (f f f f f f)).cospans [(0, 2), (0, 2), (1, 2), (1, 2)]
    [(0, 0, 4), (2, 1, 4)] := by decide +kernel
example : seq3Apply Mon [(0, 2), (0, 2), (1, 2), (1, 2)] [(0, 0, 4), (2, 1, 4)] =
    [(1, 2), (0, 2), (2, 2), (1, 2)] := by decide +kernel

universe v u

attribute [local instance] endofunctorMonoidalCategory

variable {C : Type u} [Category.{v} C] (T : C ⥤ C) [MonObj T]

/-- The monoid in the Gray category of the endofunctor 2-category. -/
abbrev monModel3 : Model3 Mon (StrictGray (MonoidalSingleObj (C ⥤ C))) := (monModel T).toModel3

/-- Evaluation of event lists in the Gray category is evaluation in the strict 2-category. -/
example (a b : Nat) (w : Word) (es : List Event) (h : seqOK Mon a b w es) :
    (monModel3 T).evalSeq a b w es h = (G2 T).evalSeq a b w es h :=
  Gens2.evalSeq_toGray (G2 T) a b w es h

/-- The value of `assoc` applied in context. -/
example := (monModel3 T).evalEv3 (a := 0) (b := 0) (w := (diagram% Mon (f f f f)).cospans) (E := E) (e := (0, 1, 4))
  (by decide +kernel) rfl

/-! ## A model must prove its 4-dimensional declarations -/

/-- error: Fields missing: `eq4` -/
#guard_msgs in
example : Model3 Mon (StrictGray (MonoidalSingleObj (C ⥤ C))) where
  toGens3 := (monModel3 T).toGens3
  rel1 := (monModel3 T).rel1
  rel2 := (monModel3 T).rel2
  rel3 := (monModel3 T).rel3

end K1EvalModel3Test
