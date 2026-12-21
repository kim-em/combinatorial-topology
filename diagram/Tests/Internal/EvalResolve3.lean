import Tests.Internal.EvalModel3
import Diagram.Tactic.Internal

/-!
# Reading 3-diagrams as 3-events (K1-eval)

Every atomic 3-cone of the internal monoid `Mon` reads as its own generator (`tagged3B`).
The associator as a 3-cell reads as the single 3-event `(0, 0, assoc)` on the events of its
source (`Cell.resolve3?`). Its cone, shifted by one letter, reads as the 3-event at letter
offset `1` on `f f f f` (`resolve3`). A cospan that is not a 3-event is rejected. The
resolved cell evaluates in the Gray model of the monoid, and the value does not depend on the
resolution (`evalCell3_unique`).
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory MonoidalCategory
open K1EvalMonTest K1EvalModel3Test

namespace K1EvalResolve3Test

example : tagged3B Mon = true := by decide +kernel

/-- The associator as a checked 3-cell. -/
def assocCell : Cell Mon 3 (diagram% Mon ((m f) ; m)) (diagram% Mon ((f m) ; m)) := by
  diagram internal using Mon
    start diagram% Mon ((m f) ; m)
    attach assoc at target
    finish diagram% Mon ((f m) ; m)

/-- The associator cell reads as one 3-event on the events `m` at `0`, then `m` at `0`. -/
example : (Cell.resolve3? assocCell).map (fun r => (r.E, r.L, seq3Apply Mon r.E r.L)) =
    some ([(0, 2), (0, 2)], [(0, 0, 4)], [(1, 2), (0, 2)]) := by decide +kernel

/-- The cone of `assoc`, shifted by one letter. -/
def shifted : List (Cospan (Rew 2)) :=
  ((atom3 Mon 4).map (Cospan.shift 2 [0, 1])).toList

/-- On `f f f f`, with `m` at `1`, again at `1`, then at `0`, it reads as `assoc` at offset `1`. -/
example : resolve3 Mon 0 0 (diagram% Mon (f f f f)).cospans [(1, 2), (1, 2), (0, 2)] shifted =
    some [(0, 1, 4)] := by decide +kernel

/-- Unshifted, it does not apply there: the events at offset `0` are not its source. -/
example : resolve3 Mon 0 0 (diagram% Mon (f f f f)).cospans [(1, 2), (1, 2), (0, 2)]
    (atom3 Mon 4).toList = none := by decide +kernel

/-- An identity cospan is not a 3-event. -/
example : resolve3 Mon 0 0 (diagram% Mon (f f)).cospans [(0, 2)] [⟨[], []⟩] = none := by
  decide +kernel

universe v u

attribute [local instance] endofunctorMonoidalCategory

variable {C : Type u} [Category.{v} C] (T : C ⥤ C) [MonObj T]

/-- The value of the associator cell in the Gray model. -/
example (r : Resolution3 assocCell) := evalCell3 (monModel3 T).toGens3 r

/-- It does not depend on the resolution. -/
example (r r' : Resolution3 assocCell) :
    HEq (evalCell3 (monModel3 T).toGens3 r) (evalCell3 (monModel3 T).toGens3 r') :=
  evalCell3_unique _ (tagged_of_taggedB Mon (by decide +kernel))
    (tagged3_of_tagged3B Mon (by decide +kernel)) r r'

end K1EvalResolve3Test
