import Diagram.Conventional.Select
import Diagram.Tactic.Conventional
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Pattern-directed diagram moves (no numeric layer ranges)

* `diagram_rw lhs [rule]` (no `at`) rewrites the unique occurrence of the rule's left-hand side,
  first exposing it by proved interchanges of independent layers ("selection under whiskering").
  With several occurrences it fails and lists them; `diagram_rw lhs [rule] occ n` picks the
  `n`-th.  `diagram_rw lhs [rule] at i j` (in `Diagram.Tactic.Conventional`) remains available.
* `diagram_insert lhs [rule] at k w` inserts the right-hand side of a rule with a structural
  left-hand side at boundary `k` (0 = top), on the wires from position `w` (0-based).
* `diagram_close_interchange` closes a goal whose sides agree up to interchanges and coherence.
* `diagram_exact h` closes the goal with `h` when the two equations agree up to coherence.
* `diagram_contract_antipode lhs` contracts the antipode pattern `Δ ≫ 𝒮 ▷ X ≫ μ` or
  `Δ ≫ X ◁ 𝒮 ≫ μ` (`HopfObj.antipode_left` / `antipode_right`) to `ε ≫ η`, wherever it can be
  exposed; it refuses an ambiguous selection.
-/

namespace Diagram.Tactic

open Lean Meta Elab Tactic
open Diagram.Conventional

/-- `diagram_rw lhs [rule]` rewrites the unique (or `occ n`-th) occurrence of the rule. -/
syntax (name := diagramRwAuto)
  "diagram_rw " (diagSide)? " [" ("← ")? term "]" (&" occ " num)? : tactic

elab_rules : tactic
  | `(tactic| diagram_rw $[$side]? [$[←%$rev]? $rule] $[occ $n]?) => withMainContext do
    let rhs := isRhs side
    let (l, r) ← goalSides (← getMainGoal)
    let h ← elabRule rule rev.isSome
    Term.synthesizeSyntheticMVars (postpone := .yes)
    let (new, pf, _) ← rewriteAuto (if rhs then r else l) h (n.map (·.getNat))
    Term.synthesizeSyntheticMVarsNoPostponing
    replaceSide rhs new pf

/-- `diagram_insert lhs [rule] at k w`: insert the right-hand side of a rule whose left-hand side
is structural, at boundary `k` (0 = top), on the wires starting at position `w` (0-based). -/
syntax (name := diagramInsert)
  "diagram_insert " (diagSide)? " [" ("← ")? term "]" " at " num num : tactic

elab_rules : tactic
  | `(tactic| diagram_insert $[$side]? [$[←%$rev]? $rule] at $k $w) => withMainContext do
    let rhs := isRhs side
    let (l, r) ← goalSides (← getMainGoal)
    let h ← elabRule rule rev.isSome
    Term.synthesizeSyntheticMVars (postpone := .yes)
    let (new, pf) ← insertAt (if rhs then r else l) k.getNat w.getNat h
    Term.synthesizeSyntheticMVarsNoPostponing
    replaceSide rhs new pf

/-- `diagram_exact h` closes `L = R` from `h : L' = R'` when `L, L'` and `R, R'` have the same
layered diagrams (they differ by structural isomorphisms and the splitting of `⊗ₘ`). -/
elab "diagram_exact " t:term : tactic => withMainContext do
  let g ← getMainGoal
  let (l, r) ← goalSides g
  let h ← elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let h ← instantiateMVars h
  let some (_, l', r') := (← whnfR (← inferType h)).eq?
    | throwError "diagram_exact: not an equation{indentExpr (← inferType h)}"
  let p ← mkEqTrans (← mkEqTrans (← proveCoherent l l') h) (← proveCoherent r' r)
  g.assign p
  replaceMainGoal []

/-- Contract the (unique) antipode pattern `Δ ≫ 𝒮 ▷ X ≫ μ` or `Δ ≫ X ◁ 𝒮 ≫ μ` to `ε ≫ η`, using
`HopfObj.antipode_left` or `HopfObj.antipode_right` in the direction of the Lean theorem. -/
syntax (name := diagramContractAntipode)
  "diagram_contract_antipode" (ppSpace diagSide)? (&" occ " num)? : tactic

elab_rules : tactic
  | `(tactic| diagram_contract_antipode $[$side]? $[occ $n]?) => withMainContext do
    let rhs := isRhs side
    let (l, r) ← goalSides (← getMainGoal)
    let e := if rhs then r else l
    let mut found : Array (Name × Occurrence) := #[]
    for nm in [``CategoryTheory.HopfObj.antipode_left, ``CategoryTheory.HopfObj.antipode_right] do
      let h ← elabRule (mkIdent nm) false
      Term.synthesizeSyntheticMVars (postpone := .yes)
      let (_, occs) ← findOccurrences e h
      found := found ++ occs.map (nm, ·)
    let pick ← match n.map (·.getNat), found.toList with
      | none, [o] => pure o
      | none, [] => throwError "diagram: no antipode pattern `Δ ≫ 𝒮 ▷ X ≫ μ` or \
          `Δ ≫ X ◁ 𝒮 ≫ μ` can be exposed"
      | some k, os =>
        if 1 ≤ k ∧ k ≤ os.length then pure os[k - 1]! else
          throwError "diagram: occurrence {k} requested but there are {os.length}"
      | none, os => throwError "diagram: {os.length} antipode patterns, at layers \
          {os.map fun (nm, o) => m!"{o.sel.map (· + 1)} ({nm})"}; choose one with `occ n`"
    let (new, pf, _) ← rewriteAuto e pick.2.rule
    replaceSide rhs new pf

/-- `diagram_close_interchange` closes an equation whose two sides have the same layers up to
interchanges of independent layers (at most six) and coherence. -/
elab "diagram_close_interchange" : tactic => withMainContext do
  let g ← getMainGoal
  let (l, r) ← goalSides g
  g.assign (← proveUpToExchange l r)
  replaceMainGoal []

end Diagram.Tactic
