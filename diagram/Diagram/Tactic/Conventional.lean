module

public meta import Diagram.Conventional.Layered
public import Diagram.Conventional.Layered
public meta import Mathlib.Tactic.Linter.UnusedTactic
public import Mathlib.Tactic.Linter.UnusedTactic

/-!
# Tactics for selected rewrites on layered diagrams (conventional mode, monoidal categories)

* `diagram_show` logs the layer tables of both sides of the goal.
* `diagram_rw lhs [rule] at i j` rewrites layers `i..j` (1-based, inclusive) of the left-hand
  side with `rule : l = r`, *under whatever whiskering the selection sits in*.  Use `[← rule]` for
  the reverse direction and `rhs` to edit the right-hand side.
* `diagram_exchange lhs at i` exchanges layers `i` and `i+1` (interchange law).
* `diagram_close` closes a goal whose two sides have the same layered diagram (up to interchange).

Every step produces an ordinary proof term (`Eq.mpr` of a chain of `Eq.trans`), assembled from
`split_*`, `congrArg` on an explicit one-hole context, the rule, and Mathlib's `monoidal`.
After each step the edited side is put in canonical layered form, so that layer `k` is the
`k`-th `≫`-factor of the displayed side.
-/

public meta section

namespace Diagram.Tactic

open Lean Meta Elab Tactic
open Diagram.Conventional

/-- Which side of an equation to edit. -/
syntax diagSide := &"lhs" <|> &"rhs"

/-- Is the side `rhs`? -/
def isRhs : Option (TSyntax ``diagSide) → Bool
  | some s => (s.raw.find? (·.isAtom)).any (·.getAtomVal == "rhs")
  | none => false

/-- The two sides of an equality goal. -/
def goalSides (g : MVarId) : MetaM (Expr × Expr) := do
  let some (_, l, r) := (← whnfR (← instantiateMVars (← g.getType))).eq?
    | throwError "diagram: the goal is not an equation{indentExpr (← g.getType)}"
  return (l, r)

/-- Replace one side of the goal by `new`, given `pf : old = new`. -/
def replaceSide (rhs : Bool) (new pf : Expr) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (l, r) ← goalSides g
    if rhs then
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq l new) (← g.getTag)
      g.assign (← mkEqTrans m (← mkEqSymm pf))
      replaceMainGoal [m.mvarId!]
    else
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq new r) (← g.getTag)
      g.assign (← mkEqTrans pf m)
      replaceMainGoal [m.mvarId!]

/-- Elaborate a rule, instantiating leading binders with metavariables. -/
def elabRule (stx : Term) (symm : Bool) : TacticM Expr := do
  let h ← elabTerm stx none (mayPostpone := true)
  let ty ← instantiateMVars (← inferType h)
  let (xs, _, _) ← forallMetaTelescopeReducing ty
  let h := mkAppN h xs
  if symm then mkEqSymm h else return h

/-- `diagram_show` logs the layered diagrams of both sides of the goal. -/
syntax (name := diagramShow) "diagram_show" : tactic

allow_unused_tactic Diagram.Tactic.diagramShow

elab_rules : tactic | `(tactic| diagram_show) => withMainContext do
  let (l, r) ← goalSides (← getMainGoal)
  let dl ← (← reify l).toMessageData
  let dr ← (← reify r).toMessageData
  logInfo m!"lhs : {dl}\nrhs : {dr}"

/-- `diagram_rw lhs [rule] at i j` rewrites layers `i..j` (1-based, inclusive) of the chosen side
with `rule`, under the common whiskering of the selection. -/
syntax (name := diagramRw) "diagram_rw " (diagSide)? " [" ("← ")? term "]" " at " num num : tactic

elab_rules : tactic
  | `(tactic| diagram_rw $[$side]? [$[←%$rev]? $rule] at $i $j) => withMainContext do
    let rhs := isRhs side
    let (l, r) ← goalSides (← getMainGoal)
    let h ← elabRule rule rev.isSome
    let (new, pf) ← rewriteBlock (if rhs then r else l) i.getNat j.getNat h
    Term.synthesizeSyntheticMVarsNoPostponing
    replaceSide rhs new pf

/-- `diagram_exchange lhs at i` exchanges layers `i` and `i+1` of the chosen side. -/
syntax (name := diagramExchange) "diagram_exchange " (diagSide)? " at " num : tactic

elab_rules : tactic
  | `(tactic| diagram_exchange $[$side]? at $i) => withMainContext do
    let rhs := isRhs side
    let (l, r) ← goalSides (← getMainGoal)
    let (new, pf) ← exchangeLayers (if rhs then r else l) i.getNat
    replaceSide rhs new pf

/-- `diagram_close` closes an equation whose two sides have the same layered diagram, up to
interchange of independent layers. -/
elab "diagram_close" : tactic => withMainContext do
  let g ← getMainGoal
  let (l, r) ← goalSides g
  g.assign (← proveCoherentModExchange l r)
  replaceMainGoal []

end Diagram.Tactic
