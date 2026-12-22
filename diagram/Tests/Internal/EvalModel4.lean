import Diagram.Internal.Eval.Model4
import Diagram.Tactic.Internal

/-!
# 4-events (K1-eval, `n = 4`)

A presentation with a 4-generator `inv : assoc ; assoc' ⇛ id`, whose sides are lists of
3-generator events. Its declared boundary reads as heights and 3-events (`bd4Ev?`); it applies
as a 4-event in context, shifted by events and letters (kernel `decide`); and every `Gens4`
gives the 4-event a value. A `Model4` missing its 5-dimensional obligations is rejected.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory

namespace K1EvalModel4Test

diagram_signature M4 where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell assoc : (m f) ; m => (f m) ; m
  cell assoc' : (f m) ; m => (m f) ; m
  cell inv : assoc ; assoc' => id ((m f) ; m)

/-- The boundary of `inv`: the events of `(m f) ; m`, and its sides as 3-events. -/
example : (bd4Ev? M4 5).map (fun d => (d.a, d.b, flat d.hs)) = some (0, 0, [(0, 2), (0, 2)]) := by
  decide +kernel
example : (bd4Ev? M4 5).map (fun d => (d.L, d.L')) =
    some (([(0, 0, 3), (0, 0, 4)] : List Ev3), ([] : List Ev3)) := by decide +kernel

/-- `(m f f) ; (m f) ; m` on `f f f f`, with `assoc ; assoc'` on its last two events. -/
abbrev E₁ : List Event := [(0, 2), (0, 2), (0, 2)]
abbrev L₁ : List Ev3 := [(1, 0, 3), (1, 0, 4)]

example : seq3OK M4 0 0 (diagram% M4 (f f f f)).cospans E₁ L₁ := by decide +kernel

/-- `inv` applies at event offset `1`: it deletes both 3-events. -/
example : ev4OK M4 0 0 (diagram% M4 (f f f f)).cospans E₁ L₁ (0, 1, 0, 5) := by decide +kernel
example : ev4Apply M4 L₁ (0, 1, 0, 5) = [] := by decide +kernel
example : (ev4Code M4 (0, 1, 0, 5)).isSome := by decide +kernel

/-- It does not apply at event offset `0`. -/
example : ¬ ev4OK M4 0 0 (diagram% M4 (f f f f)).cospans E₁ L₁ (0, 0, 0, 5) := by decide +kernel

/-- `(f m f) ; (f m) ; m` on `f f f f`: `inv` applies at letter offset `1`. -/
abbrev E₂ : List Event := [(1, 2), (1, 2), (0, 2)]
abbrev L₂ : List Ev3 := [(0, 1, 3), (0, 1, 4)]

example : ev4OK M4 0 0 (diagram% M4 (f f f f)).cospans E₂ L₂ (0, 0, 1, 5) := by decide +kernel
example : seq4OK M4 0 0 (diagram% M4 (f f f f)).cospans E₂ L₂ [(0, 0, 1, 5)] := by decide +kernel
example : seq4Apply M4 L₂ [(0, 0, 1, 5)] = [] := by decide +kernel

/-- Every `Gens4` gives the 4-event a value: a 4-cell from the value of `L₁` to the value of
the empty list of 3-events. -/
example {B : Type*} [Category B] [GraySesqui B] (G : Gens4 M4 B) :=
  G.evalEv4 (a := 0) (b := 0) (w := (diagram% M4 (f f f f)).cospans) (E := E₁) (L := L₁)
    (e := (0, 1, 0, 5)) (by decide +kernel) (by decide +kernel) rfl

/-- The lists of 4-events have values too. -/
example {B : Type*} [Category B] [GraySesqui B] (G : Gens4 M4 B) :=
  G.evalSeq4 (a := 0) (b := 0) (w := (diagram% M4 (f f f f)).cospans) (E := E₂)
    (by decide +kernel) rfl L₂ (by decide +kernel) [(0, 0, 1, 5)] (by decide +kernel)

/-! A model must prove its relations and its 5-dimensional declarations. -/

/-- error: Fields missing: `rel1`, `rel2`, `rel3`, `rel4`, `eq5` -/
#guard_msgs in
example {B : Type*} [Category B] [GraySesqui B] (G : Gens4 M4 B) : Model4 M4 B where
  toGens4 := G

end K1EvalModel4Test
