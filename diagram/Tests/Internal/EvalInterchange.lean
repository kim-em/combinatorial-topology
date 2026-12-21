import Diagram.Internal.Eval
import Diagram.Tactic.Internal

/-!
# The binary interchanger on events (K1-eval)

On the word `f f f f` of a presentation with `m : f f ⇒ f`, applying `m` to the first pair and
then to the second has the value of the other order, in every strict 2-category.  The two
event lists have different codes (`(m f f) ; (f m)` and `(f f m) ; (m f)`).
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory

namespace K1EvalInterchangeTest

diagram_signature Mag where
  object x
  arrow f : x -> x
  cell m : f f => f

theorem hm : bd2 Mag .cell 2 = some (diagram% Mag (f f), Mag.f) := by decide

/-- The four-letter word, in five blocks. -/
example : ([] ++ (diagram% Mag (f f)).cospans ++ [] ++ (diagram% Mag (f f)).cospans ++ []) =
    (diagram% Mag (f f f f)).cospans := by decide

/-- Both orders end at `f f`. -/
example : seqApply Mag (diagram% Mag (f f f f)).cospans [(0, 2), (1, 2)] =
    (diagram% Mag (f f)).cospans := by decide
example : seqApply Mag (diagram% Mag (f f f f)).cospans [(2, 2), (0, 2)] =
    (diagram% Mag (f f)).cospans := by decide

/-- The codes of the two orders differ. -/
example : seqCode Mag [(0, 2), (1, 2)] ≠ seqCode Mag [(2, 2), (0, 2)] := by decide

universe w v u
variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 Mag B)

theorem ok₁ : seqOK Mag 0 0 ([] ++ (diagram% Mag (f f)).cospans ++ [] ++ (diagram% Mag (f f)).cospans ++ [])
    [(0, 2), (1, 2)] :=
  Gens2.interchange_ok₁ (U := []) (M := []) (V := []) (x := 0) (y := 0) (z := 0) (t := 0) hm hm
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem ok₂ : seqOK Mag 0 0 ([] ++ (diagram% Mag (f f)).cospans ++ [] ++ (diagram% Mag (f f)).cospans ++ [])
    [(2, 2), (0, 2)] :=
  Gens2.interchange_ok₂ (U := []) (M := []) (V := []) (x := 0) (y := 0) (z := 0) (t := 0) hm hm
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The interchanger: `(m f f) ; (f m)` and `(f f m) ; (m f)` have equal values. -/
theorem swap : G.evalSeq 0 0 _ [(0, 2), (1, 2)] ok₁ ≫
      eqToHom (G.evalW_congr (Gens2.interchange_tgt hm hm) _ _) = G.evalSeq 0 0 _ [(2, 2), (0, 2)] ok₂ :=
  G.evalSeq_interchange (U := []) (M := []) (V := []) (x := 0) (y := 0) (z := 0) (t := 0) hm hm
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ok₁ ok₂

end K1EvalInterchangeTest
