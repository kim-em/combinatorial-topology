module

public meta import Diagram.Conventional.Select
public import Diagram.Conventional.Select
public meta import Diagram.Tactic.Conventional
public import Diagram.Tactic.Conventional
public meta import Diagram.Tactic.Braided
public import Diagram.Tactic.Braided
public meta import Mathlib.CategoryTheory.Monoidal.Hopf_
public import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Pattern-directed diagram moves (no numeric layer ranges)

* `diagram_rw lhs [rule]` (no `at`) rewrites the unique occurrence of the rule's left-hand side,
  first exposing it by proved interchanges of independent layers ("selection under whiskering").
  With several occurrences it fails and lists them; `diagram_rw lhs [rule] occ n` picks the
  `n`-th.  `diagram_rw lhs [rule] at i j` (in `Diagram.Tactic.Conventional`) remains available.
* `diagram_exact h` closes the goal with `h` when the two equations agree up to coherence.
* `diagram_contract_antipode lhs` contracts the antipode pattern `Δ ≫ 𝒮 ▷ X ≫ μ` or
  `Δ ≫ X ◁ 𝒮 ≫ μ` (`HopfObj.antipode_left` / `antipode_right`) to `ε ≫ η`, wherever it can be
  exposed; it refuses an ambiguous selection.
-/

public meta section

namespace Diagram.Tactic

open Lean Meta Elab Tactic
open Diagram.Conventional

/-- `diagram_rw lhs [rule]` rewrites the unique (or `occ n`-th) occurrence of the rule;
`diagram_rw lhs [rule] including t` keeps only the occurrences whose selected layers include a
layer displayed as `t` (e.g. `including A ◁ A ◁ Δ[A]`, as shown by `diagram_show`). -/
syntax (name := diagramRwAuto)
  "diagram_rw " (diagSide)? " [" ("← ")? term "]" (&" occ " num)? (&" including " term)? : tactic

/-- One pattern-directed rewrite of a side of the main goal. -/
def diagramRwAutoStep (rhs : Bool) (rev : Bool) (rule : Term) (occ : Option Nat)
    (incl : Option Term) : TacticM Unit := withMainContext do
  let (l, r) ← goalSides (← getMainGoal)
  let h ← elabRule rule rev
  Term.synthesizeSyntheticMVars (postpone := .yes)
  let incl ← match incl with
    | some t => do
      let t ← elabTerm t none
      Term.synthesizeSyntheticMVarsNoPostponing
      pure [← instantiateMVars t]
    | none => pure []
  let (new, pf, _) ← rewriteAuto (if rhs then r else l) h occ incl
  Term.synthesizeSyntheticMVarsNoPostponing
  replaceSide rhs new pf

elab_rules : tactic
  | `(tactic| diagram_rw $[$side]? [$[←%$rev]? $rule] $[occ $n]? $[including $t]?) =>
    diagramRwAutoStep (isRhs side) rev.isSome rule (n.map (·.getNat)) t

/-- A rule in a `diagram_rw` list: `rule` or `← rule`. -/
syntax diagRwRule := ("← ")? term

/-- `diagram_rw lhs [r₁, r₂, …]` performs the pattern-directed rewrites `r₁`, `r₂`, … in order
(each must have a unique occurrence). -/
syntax (name := diagramRwAutoSeq)
  "diagram_rw " (diagSide)? " [" diagRwRule ", " diagRwRule,+ "]" : tactic

elab_rules : tactic
  | `(tactic| diagram_rw $[$side]? [$r₀, $rs,*]) => do
    for r in #[r₀] ++ rs.getElems do
      match r with
      | `(diagRwRule| $[←%$rev]? $rule) =>
        diagramRwAutoStep (isRhs side) rev.isSome rule none none
      | _ => throwUnsupportedSyntax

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

end Diagram.Tactic
