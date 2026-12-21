import Diagram.Internal.Eval
import Diagram.Tactic.Internal

/-!
# Formation trees with whiskering nodes (K1-eval)

The tree `(m ▷ f) ; m` of the magma `m : f f ⇒ f` is typed (`FTree.OK`), its events are
`[(0, m), (0, m)]`, and its code is the code of the checked cell `(m f) ; m`, which resolves to
the tree's events.  The tree `f ◁ m` has its event at offset `1`.  The whiskering coherence law
evaluates `f ◁ m ▷ f` as the generator whiskered by `f` on both sides.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory Bicategory

namespace K1EvalGCompTest

diagram_signature Mag where
  object x
  arrow f : x -> x
  cell m : f f => f

theorem hm : bd2 Mag .cell 2 = some (diagram% Mag (f f), Mag.f) := by decide

/-- `(m ▷ f) ; m`. -/
def assocL : FTree := .comp (.whisker [] (.gen 2) Mag.f.cospans) (.gen 2)

/-- `f ◁ m`. -/
def whiskL : FTree := .whisker Mag.f.cospans (.gen 2) []

example : assocL.events = [(0, 2), (0, 2)] := rfl
example : whiskL.events = [(1, 2)] := rfl

theorem gen_ok : FTree.OK Mag 0 0 (.gen 2) (diagram% Mag (f f)).cospans Mag.f.cospans :=
  .gen hm (by decide) (by decide) (by decide)

theorem assocL_ok : FTree.OK Mag 0 0 assocL (diagram% Mag (f f f)).cospans Mag.f.cospans :=
  .comp (.whisker (x := 0) (y := 0) (by decide) (by decide) gen_ok) gen_ok

/-- The tree's code is the code of the checked cell `(m f) ; m`. -/
example : assocL.code Mag = some (diagram% Mag ((m f) ; m)).cospans := by decide

/-- It resolves to the tree's events. -/
example : resolve Mag 0 0 (diagram% Mag (f f f)).cospans (diagram% Mag ((m f) ; m)).cospans =
    some assocL.events :=
  assocL_ok.resolve (tagged_of_taggedB Mag (by decide)) (by decide)

universe w v u
variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 Mag B)

/-- The whiskering coherence law on `f ◁ m ▷ f`: the value of the shifted event is the value
of `m` whiskered by the value of `f` on both sides. -/
example (h : seqOK Mag 0 0 (diagram% Mag (f f)).cospans [(0, 2)])
    (h' : seqOK Mag 0 0 (Mag.f.cospans ++ (diagram% Mag (f f)).cospans ++ Mag.f.cospans)
      (shiftEvs 1 [(0, 2)])) :=
  G.evalSeq_whisker (u := Mag.f.cospans) (v := Mag.f.cospans) (x := 0) (y := 0) (by decide)
    (by decide) h h'

end K1EvalGCompTest
