import Diagram.Internal.Eval
import Diagram.Tactic.Internal

/-!
# Codes of typed formation trees pass the checker (K1-eval)

The magma `m : f f ⇒ f` passes the presentation checks of `Eval.TreeCheck` (`genIdsUniqueB`,
`srcPosB`, with `atomBdryB` and `atomConeB`), so the code of the typed tree `(m ▷ f) ; m` checks on
the word `f f f`, with target `f` (`FTree.OK.check`).
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval

namespace K1EvalTreeCheckTest

diagram_signature Mag where
  object x
  arrow f : x -> x
  cell m : f f => f

theorem hm : bd2 Mag .cell 2 = some (diagram% Mag (f f), Mag.f) := by decide

/-- `(m ▷ f) ; m`. -/
def assocL : FTree := .comp (.whisker [] (.gen 2) Mag.f.cospans) (.gen 2)

theorem gen_ok : FTree.OK Mag 0 0 (.gen 2) (diagram% Mag (f f)).cospans Mag.f.cospans :=
  .gen hm (by decide) (by decide) (by decide)

theorem assocL_ok : FTree.OK Mag 0 0 assocL (diagram% Mag (f f f)).cospans Mag.f.cospans :=
  .comp (.whisker (x := 0) (y := 0) (by decide) (by decide) gen_ok) gen_ok

example : genIdsUniqueB Mag = true := by decide
example : srcPosB Mag = true := by decide

theorem assocL_code : assocL.code Mag = some (diagram% Mag ((m f) ; m)).cospans := by decide

/-- The code of `(m ▷ f) ; m` checks on `f f f`, with target `f`. -/
theorem assocL_check :
    (Diag.mk (diagram% Mag (f f f)) (diagram% Mag ((m f) ; m)).cospans).check Mag.sig = .ok () ∧
      (Diag.mk (diagram% Mag (f f f)) (diagram% Mag ((m f) ; m)).cospans).tgt Mag.sig =
        .ok (Diag.mk (diagram% Mag (f f f)).src Mag.f.cospans) :=
  assocL_ok.check (genIdsUnique_of_genIdsUniqueB (by decide)) (srcPos_of_srcPosB (by decide))
    (atomBdry_of_atomBdryB Mag (by decide +kernel)) (atomCone_of_atomConeB Mag (by decide +kernel))
    assocL_code (by decide) rfl (by decide) (by decide)

end K1EvalTreeCheckTest
