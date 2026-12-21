module

public meta import Diagram.Conventional.Bicategory
public import Diagram.Conventional.Bicategory
public meta import Diagram.Tactic.Braided
public import Diagram.Tactic.Braided
public meta import Diagram.Tactic.Select
public import Diagram.Tactic.Select

/-!
# The diagram tactics on 2-cells of a bicategory (T1 breadth)

The tactics `diagram_show`, `diagram_rw … at i j`, `diagram_rw [rule] (occ n)?`
(pattern-directed), `diagram_exchange`, `diagram_insert` and `diagram_close` accept goals between 2-cells of a bicategory (whose hom-category is not
monoidal).  Nothing new to learn: the same syntax, the same occurrence invariant (layer `k` is the
`k`-th displayed `≫`-factor), with regions being the objects of the bicategory and the closer
being Mathlib's `bicategory`.

Implementation: each elaborator below handles bicategory goals and throws
`unsupportedSyntax` otherwise, so that the monoidal elaborators (`Diagram.Tactic.Conventional`,
`Diagram.Tactic.Braided`) run unchanged.
-/

public meta section

namespace Diagram.Tactic.BicatTactic

open Lean Meta Elab Tactic
open Diagram.Tactic Diagram.Tactic.MathlibCompat
open Diagram.Conventional.Bicat

/-- The two sides of the main goal, if it is an equation of bicategory 2-cells. -/
def bicatSides? : TacticM (Option (Expr × Expr)) := do
  let g ← getMainGoal
  g.withContext do
    let some (_, l, r) := (← whnfR (← instantiateMVars (← g.getType))).eq? | return none
    if ← isBicategoryCell l then return some (l, r) else return none

@[no_fallback] elab_rules : tactic
  | `(tactic| diagram_show) => withMainContext do
    let some (l, r) ← bicatSides? | throwUnsupportedSyntax
    logInfo m!"lhs : {← toMessageData (← reify l)}\nrhs : {← toMessageData (← reify r)}"

@[no_fallback] elab_rules : tactic
  | `(tactic| diagram_rw $[$side]? [$[←%$rev]? $rule] at $i $j) => withMainContext do
    let some (l, r) ← bicatSides? | throwUnsupportedSyntax
    let rhs := isRhs side
    let h ← elabRule rule rev.isSome
    let (new, pf) ← rewriteBlock (if rhs then r else l) i.getNat j.getNat h
    Term.synthesizeSyntheticMVarsNoPostponing
    replaceSide rhs new pf

@[no_fallback] elab_rules : tactic
  | `(tactic| diagram_rw $[$side]? [$[←%$rev]? $rule] $[occ $n]?) => withMainContext do
    let some (l, r) ← bicatSides? | throwUnsupportedSyntax
    let rhs := isRhs side
    let h ← elabRule rule rev.isSome
    Term.synthesizeSyntheticMVars (postpone := .yes)
    let (new, pf) ← rewriteAuto (if rhs then r else l) h (n.map (·.getNat))
    Term.synthesizeSyntheticMVarsNoPostponing
    replaceSide rhs new pf

@[no_fallback] elab_rules : tactic
  | `(tactic| diagram_exchange $[$side]? at $i) => withMainContext do
    let some (l, r) ← bicatSides? | throwUnsupportedSyntax
    let rhs := isRhs side
    let (new, pf) ← exchangeLayers (if rhs then r else l) i.getNat
    replaceSide rhs new pf

@[no_fallback] elab_rules : tactic
  | `(tactic| diagram_insert $[$side]? [$[←%$rev]? $rule] at $k $[wire $n]?) => withMainContext do
    let some (l, r) ← bicatSides? | throwUnsupportedSyntax
    let rhs := isRhs side
    let h ← elabRule rule rev.isSome
    let (new, pf) ← insertAt (if rhs then r else l) k.getNat h (n.map (·.getNat))
    Term.synthesizeSyntheticMVarsNoPostponing
    replaceSide rhs new pf

@[no_fallback] elab_rules : tactic
  | `(tactic| diagram_close) => withMainContext do
    let some (l, r) ← bicatSides? | throwUnsupportedSyntax
    let g ← getMainGoal
    g.assign (← proveCoherentModExchange l r)
    replaceMainGoal []

end Diagram.Tactic.BicatTactic
