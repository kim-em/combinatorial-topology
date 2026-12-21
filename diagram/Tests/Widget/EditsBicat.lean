import Diagram.Widget
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Diagram editor on goals between 2-cells of a bicategory (T1 backend)

The scene of a bicategory goal (`mode = "bicategory"`, wires are 1-cells) and T1's
`rightZigzag_idempotent_of_left_triangle` driven by planned actions: the same vocabulary as for
monoidal goals, elaborated by T1's bicategory tactics.
-/

open CategoryTheory Bicategory
open Lean Elab Tactic Diagram.Widget

namespace Diagram.Tests.Widget.Bicat

universe w₁ v₁ u₁

def act (kind side : String) (i j : Nat) : EditAction :=
  { kind, side, i, j, rule := 0, symm := false }

def check (b : Bool) (msg : String) : TacticM Unit := unless b do throwError "check failed: {msg}"

def suggested (rules : Array String) (sel : Selection) : TacticM (Array String) := do
  let g ← getMainGoal
  let t ← g.withContext (ruleTable rules)
  return (← suggestFor g t rules.size sel).map (·.2.tactic)

def step (a : EditAction) (rules : Array String) (expect : String) : TacticM Unit := do
  match ← planAction (← getMainGoal) rules a with
  | .error e => throwError "planAction failed: {e}"
  | .ok r =>
    unless r.tactic == expect do throwError "expected `{expect}`, planned `{r.tactic}`"
    let .ok stx := Parser.runParserCategory (← getEnv) `tactic r.tactic | throwError "parse"
    evalTactic stx

/-! ## Bicategories (T1): the same vocabulary on 2-cells -/

variable {𝔅 : Type u₁} [Bicategory.{w₁, v₁} 𝔅] {a b : 𝔅} {f : a ⟶ b} {g : b ⟶ a}

/-- T1's `rightZigzag_idempotent_of_left_triangle`, driven by planned actions. -/
example (u : 𝟙 a ⟶ f ≫ g) (c : g ≫ f ⟶ 𝟙 b) (h : leftZigzag u c = (λ_ _).hom ≫ (ρ_ _).inv) :
    rightZigzag u c ⊗≫ rightZigzag u c = rightZigzag u c := by
  run_tac do
    let s ← sceneOfGoal 0 (← getMainGoal)
    check (s.mode == "bicategory") s!"mode {s.mode}"
    check (s.sides.all (·.error?.isNone)) s!"sides: {s.sides.map (·.error?)}"
    check (s.sides[0]!.layers.size == 4 && s.sides[1]!.layers.size == 2) "layer counts"
    let ts ← suggested #["h"] { side := "lhs", layers := #[2] }
    check (ts.contains "diagram_exchange lhs at 2") s!"bicat exchange: {ts}"
  run_tac step (act "exchange" "lhs" 2 2) #["h"] "diagram_exchange lhs at 2"
  run_tac step (act "exchange" "lhs" 3 3) #["h"] "diagram_exchange lhs at 3"
  run_tac step (act "exchange" "lhs" 1 1) #["h"] "diagram_exchange lhs at 1"
  run_tac do
    let ts ← suggested #["h"] { side := "lhs", layers := #[2, 3] }
    check (ts.take 2 == #["diagram_rw lhs [h]", "diagram_rw lhs [h] at 2 3"]) s!"bicat rw: {ts}"
  run_tac step (act "rewrite" "lhs" 2 3) #["h"] "diagram_rw lhs [h] at 2 3"
  run_tac step (act "close" "lhs" 0 0) #[] "diagram_close"

end Diagram.Tests.Widget.Bicat
