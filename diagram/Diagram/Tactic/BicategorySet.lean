module

public meta import Diagram.Tactic.Bicategory
public import Diagram.Tactic.Bicategory

/-!
# `diagram_rw … at {i, j, …}` on 2-cells of a bicategory (U2, additive to T1)

T1's bicategory backend (`Diagram.Tactic.Bicategory`) covers `diagram_rw … at i j`, the
pattern-directed `diagram_rw [rule] (occ n)?`, `diagram_exchange`, `diagram_insert` and
`diagram_close`.  This file adds the *set* form of `Diagram.Tactic.Braided`'s `diagramRwSet` for
bicategory goals, so that the editor's non-contiguous selections replay as one positional line:
the selected layers are first made contiguous by proved exchanges of independent layers
(`Bicat.exchangeLayers`), then the block is rewritten (`Bicat.rewriteBlock`).  Monoidal goals are
left to the monoidal elaborator (`throwUnsupportedSyntax`).

Kept in its own file so that it touches none of C0/C1/T1's files.
-/

public meta section

namespace Diagram.Tactic.BicatTactic

open Lean Meta Elab Tactic
open Diagram.Tactic
open Diagram.Conventional.Bicat

/-- Swap entries `j` and `j + 1` of an array. -/
private def swapAdj {α : Type} [Inhabited α] (a : Array α) (j : Nat) : Array α :=
  (a.set! j a[j + 1]!).set! (j + 1) a[j]!

/-- The bicategory analogue of `Diagram.Conventional.gatherLayers`: make the selected layers
`sel` (1-based) of the 2-cell `e` contiguous by proved exchanges.  Returns
`(e', proof of e = e', i, j)` where `i..j` is the selected block of `e'`. -/
def gatherLayersBicat (e : Expr) (sel : List Nat) : MetaM (Expr × Expr × Nat × Nat) := do
  let D ← reify e
  let n := D.layers.size
  for k in sel do
    unless 1 ≤ k ∧ k ≤ n do
      throwError "diagram: layer {k} is out of bounds (the diagram has {n} layers)"
  if sel.isEmpty then throwError "diagram: empty selection"
  let mut tags : Array Bool := (Array.range n).map fun k => sel.contains (k + 1)
  let mut cur := e
  let mut pf ← mkEqRefl e
  for _ in [0:n * n + 1] do
    let some first := tags.findIdx? id | unreachable!
    let last := n - 1 - ((tags.reverse.findIdx? id).getD 0)
    let some u := (List.range n).find? fun u => first < u ∧ u < last ∧ !tags[u]!
      | return (cur, pf, first + 1, last + 1)
    let up : MetaM (Expr × Expr × Array Bool) := do
      let mut c := cur; let mut p := pf; let mut t := tags
      let mut j := u
      while j > first do
        j := j - 1
        let (c', p') ← exchangeLayers c (j + 1)
        c := c'; p ← mkEqTrans p p'; t := swapAdj t j
      return (c, p, t)
    let down : MetaM (Expr × Expr × Array Bool) := do
      let mut c := cur; let mut p := pf; let mut t := tags
      for j in [u:last] do
        let (c', p') ← exchangeLayers c (j + 1)
        c := c'; p ← mkEqTrans p p'; t := swapAdj t j
      return (c, p, t)
    let (c, p, t) ← try up catch _ => try down catch ex =>
      throwError "diagram: cannot make the selection contiguous: layer {u + 1} can be moved \
        neither above nor below the selected layers\n{ex.toMessageData}"
    cur := c; pf := p; tags := t
  throwError "diagram: gathering the selection did not terminate"

@[no_fallback] elab_rules : tactic
  | `(tactic| diagram_rw $[$side]? [$[←%$rev]? $rule] at {$ks,*}) => withMainContext do
    let some (l, r) ← bicatSides? | throwUnsupportedSyntax
    let rhs := isRhs side
    let e := if rhs then r else l
    let (e₁, p₁, i, j) ← gatherLayersBicat e (ks.getElems.toList.map (·.getNat))
    let h ← elabRule rule rev.isSome
    let (new, p₂) ← rewriteBlock e₁ i j h
    Term.synthesizeSyntheticMVarsNoPostponing
    replaceSide rhs new (← mkEqTrans p₁ p₂)

end Diagram.Tactic.BicatTactic

end
