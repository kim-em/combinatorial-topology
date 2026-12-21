import Diagram.Internal.Eval
import Diagram.Tactic.Internal

/-!
# N4 equivalence and evaluation (K1-eval)

On checked codes with no weak unit in any slice and no identity level, N4 equivalence is
equality of codes (`eq_of_equivalent`), so it implies equal evaluation
(`evalCellH_eq_of_equivalent`). The converse fails. The two sides of the interchanger on
`f f f f` have equal values in every strict 2-category (`K1EvalInterchangeTest.swap`), but
they are not `Equivalent`: their canonical codes differ (`codeEquiv?`, kernel `decide`).

With an identity level appended, `left` stays `Equivalent` to itself, and the two cells have
equal values (`leftI_eval`, through `evalCellH_eq_of_equivalent_unitFree`).
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval Diagram.Typing Diagram.Theory.Decide
  CategoryTheory

namespace K1EvalNormalTest

diagram_signature Mag where
  object x
  arrow f : x -> x
  cell m : f f => f

/-- `m` on the first pair, then on the second. -/
def left : Diag 2 := diagram% Mag ((m f f) ; (f m))
/-- `m` on the last pair, then on the first. -/
def right : Diag 2 := diagram% Mag ((f f m) ; (m f))

example : left.check Mag.sig = .ok () := by decide +kernel
example : right.check Mag.sig = .ok () := by decide +kernel
example : unitFree Mag.sig left = true ∧ levelFree left = true := by decide +kernel
example : unitFree Mag.sig right = true ∧ levelFree right = true := by decide +kernel

theorem lawful : LabelLawful Mag.sig := labelLawful?_sound (by decide +kernel)

/-- **The interchanger is not an N4 equivalence.** -/
theorem interchange_not_equivalent {X Y : VDiag (labLevel Mag.sig) 1}
    (hX : decV? Mag.sig 1 left = some X) (hY : decV? Mag.sig 1 right = some Y) :
    ¬ Equivalent _ 1 X Y :=
  not_equivalent_of_codeEquiv? Mag.sig lawful hX hY (by decide +kernel)

/-- An identity level is excluded by `levelFree`. -/
example : levelFree (Diag.mk (diagram% Mag (f f)) (Mag.m.cospans ++ [⟨Rew.mk [], Rew.mk []⟩]) :
    Diag 2) = false := by decide +kernel

/-- `left` with an identity level appended. -/
def leftI : Diag 2 := Diag.mk left.src (left.cospans ++ [⟨Rew.mk [], Rew.mk []⟩])

example : leftI.check Mag.sig = .ok () := by decide +kernel
example : unitFree Mag.sig leftI = true ∧ levelFree leftI = false := by decide +kernel

theorem decV_leftI : (decV? Mag.sig 1 leftI).isSome := by decide +kernel
theorem decV_left : (decV? Mag.sig 1 left).isSome := by decide +kernel

/-- N4 identifies `leftI` with `left`. -/
theorem leftI_equiv : codeEquiv? Mag.sig 1 leftI left = true := by decide +kernel

universe w v u

/-- **An identity level does not change the value**, through N4: cells with codes `leftI` and
`left` have equal values in every strict 2-category model. -/
theorem leftI_eval {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 Mag B)
    {s t : Diag 1} {c c' : Cell Mag 2 s t} (hc : c.code = leftI) (hc' : c'.code = left)
    (r : ResolutionH c) (r' : ResolutionH c') : HEq (evalCellH G r) (evalCellH G r') := by
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp decV_leftI
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp decV_left
  refine evalCellH_eq_of_equivalent_unitFree G (tagged_of_taggedB Mag (by decide)) lawful r r'
    (by rw [hc]; decide +kernel) (by rw [hc']; decide +kernel) (hc ▸ hX) (hc' ▸ hY)
    ((codeEquiv?_iff Mag.sig lawful hX hY).mp leftI_equiv)

end K1EvalNormalTest
