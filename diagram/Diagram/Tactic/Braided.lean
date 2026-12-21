module

public meta import Diagram.Tactic.Conventional
public import Diagram.Tactic.Conventional
public meta import Diagram.Conventional.Braided
public import Diagram.Conventional.Braided
public meta import Diagram.Conventional.PermBraid
public import Diagram.Conventional.PermBraid

/-!
# Tactics for crossings, insertions and non-contiguous selections

All of these edit one side of an equation goal (`lhs` by default) and leave it in canonical
layered form, so that layer `k` is the `k`-th displayed `≫`-factor.

* `diagram_slide lhs at i`: naturality of the braiding.  Slides the morphism at layer `i` down
  through the crossing at layer `i + 1`, or the morphism at layer `i + 1` up through the crossing at
  layer `i`.  The morphism may occupy part of a compound strand of the crossing.
* `diagram_expand lhs` / `diagram_expand lhs at i`: expand crossings of compound strands into
  crossings of their parts (hexagon identities) and unfold `tensorμ`/`tensorδ`, everywhere or only
  starting from layer `i`.
* `diagram_insert lhs [rule] at k`: insert the right-hand side of a rule whose left-hand side has no
  layers (e.g. `← Iso.hom_inv_id e`, inserting `e.hom ≫ e.inv`) below layer `k` (`k = 0`: at the
  top).  `diagram_insert lhs [rule] at k wire n` places it with `n` wires on its left.
* `diagram_rw lhs [rule] at {i, j, …}`: rewrite a selection of layers that need not be adjacent;
  the unselected layers in between are first moved out of the way by proved exchanges.

* `diagram_braid`: close an equation between two permutation braids (all crossings positive, or
  all inverse, no two strands crossing twice) of the same permutation, by braid moves
  (`Diagram.Conventional.PermBraid`).

`diagram_close` (in `Diagram.Tactic.Conventional`) also accepts sides that differ by interchange of
independent layers.
-/

public meta section

namespace Diagram.Tactic

open Lean Meta Elab Tactic
open Diagram.Conventional

/-- `diagram_slide lhs at i` slides a morphism through an adjacent crossing (layers `i`, `i+1`). -/
syntax (name := diagramSlide) "diagram_slide " (diagSide)? " at " num : tactic

elab_rules : tactic
  | `(tactic| diagram_slide $[$side]? at $i) => withMainContext do
    let rhs := isRhs side
    let (l, r) ← goalSides (← getMainGoal)
    let (new, pf) ← slideThrough (if rhs then r else l) i.getNat
    replaceSide rhs new pf

/-- `diagram_expand lhs (at i)?` expands crossings of compound strands and `tensorμ`/`tensorδ`. -/
syntax (name := diagramExpand) "diagram_expand" (ppSpace diagSide)? (" at " num)? : tactic

elab_rules : tactic
  | `(tactic| diagram_expand $[$side]? $[at $i]?) => withMainContext do
    let rhs := isRhs side
    let (l, r) ← goalSides (← getMainGoal)
    let e := if rhs then r else l
    let (new, pf) ← expandAll e (i.map (·.getNat))
    if ← withReducible <| isDefEq new e then
      throwError "diagram_expand: nothing to expand"
    replaceSide rhs new pf

/-- `diagram_insert lhs [rule] at k (wire n)?` inserts material below layer `k`. -/
syntax (name := diagramInsert)
  "diagram_insert " (diagSide)? " [" ("← ")? term "]" " at " num (" wire " num)? : tactic

elab_rules : tactic
  | `(tactic| diagram_insert $[$side]? [$[←%$rev]? $rule] at $k $[wire $n]?) => withMainContext do
    let rhs := isRhs side
    let (l, r) ← goalSides (← getMainGoal)
    let h ← elabRule rule rev.isSome
    let (new, pf) ← insertAt (if rhs then r else l) k.getNat h (n.map (·.getNat))
    Term.synthesizeSyntheticMVarsNoPostponing
    replaceSide rhs new pf

/-- `diagram_insert lhs [rule] above t` / `below t` inserts material directly above (on the
inputs of) or below (on the outputs of) the unique layer whose atom or displayed factor is `t`. -/
syntax (name := diagramInsertNear)
  "diagram_insert " (diagSide)? " [" ("← ")? term "]" (&" above " <|> &" below ") term : tactic

/-- Run `diagram_insert … above/below t`. -/
def diagramInsertNearStep (rhs rev below : Bool) (rule t : Term) : TacticM Unit :=
  withMainContext do
    let (l, r) ← goalSides (← getMainGoal)
    let h ← elabRule rule rev
    let t ← elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    let (new, pf) ← insertNear (if rhs then r else l) (← instantiateMVars t) h below
    Term.synthesizeSyntheticMVarsNoPostponing
    replaceSide rhs new pf

elab_rules : tactic
  | `(tactic| diagram_insert $[$side]? [$[←%$rev]? $rule] above $t) =>
    diagramInsertNearStep (isRhs side) rev.isSome false rule t
  | `(tactic| diagram_insert $[$side]? [$[←%$rev]? $rule] below $t) =>
    diagramInsertNearStep (isRhs side) rev.isSome true rule t

/-- `diagram_rw lhs [rule] at {i, j, …}` rewrites a non-contiguous selection of layers, after
gathering it by exchanges. -/
syntax (name := diagramRwSet)
  "diagram_rw " (diagSide)? " [" ("← ")? term "]" " at " "{" num,+ "}" : tactic

elab_rules : tactic
  | `(tactic| diagram_rw $[$side]? [$[←%$rev]? $rule] at {$ks,*}) => withMainContext do
    let rhs := isRhs side
    let (l, r) ← goalSides (← getMainGoal)
    let e := if rhs then r else l
    let (e₁, p₁, i, j) ← gatherLayers e (ks.getElems.toList.map (·.getNat))
    let h ← elabRule rule rev.isSome
    let (new, p₂) ← rewriteBlock e₁ i j h
    Term.synthesizeSyntheticMVarsNoPostponing
    replaceSide rhs new (← mkEqTrans p₁ p₂)

/-- `diagram_braid` closes `lhs = rhs` when both sides are permutation braids of the same
permutation: composites of crossings (all `(β_ _ _).hom`, or all `(β_ _ _).inv`) and structural
isomorphisms in which no two strands cross twice. Crossings of compound strands are expanded first.
The proof is a chain of Yang–Baxter moves and exchanges of independent crossings. -/
elab "diagram_braid" : tactic => withMainContext do
  let g ← getMainGoal
  let (l, r) ← goalSides g
  g.assign (← provePermBraid l r)
  replaceMainGoal []

end Diagram.Tactic
