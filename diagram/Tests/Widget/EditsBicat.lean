import Diagram.Widget
import Diagram.Tactic.Template.Breadth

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

/-! ## U2: regions, the literal view, non-contiguous selections, the palette -/

/-- The scene draws the objects between the wires (`regions`), and the literal view of the
source (`rightZigzag u c` as written, with the structural `⊗≫` layer and its unit wires). -/
example (u : 𝟙 a ⟶ f ≫ g) (c : g ≫ f ⟶ 𝟙 b) (h : leftZigzag u c = (λ_ _).hom ≫ (ρ_ _).inv) :
    rightZigzag u c ⊗≫ rightZigzag u c = rightZigzag u c := by
  run_tac do
    let s ← sceneOfGoal 0 (← getMainGoal)
    let l := s.sides[0]!
    check (l.regions? == some #[#["b", "a"], #["b", "a", "b", "a"], #["b", "a"],
      #["b", "a", "b", "a"], #["b", "a"]]) s!"regions {l.regions?}"
    let some lit := l.structural? | throwError "no literal view"
    check (lit.layers.map (·.kind) == #["atom", "structural", "atom"]) "literal kinds"
    check (lit.layers[1]!.label == "⊗𝟙.hom") s!"label {lit.layers[1]!.label}"
    check (lit.wires.any (·.sort == "U")) "unit wires in the literal view"
    check (lit.regions?.isSome) "literal regions"
  -- a non-contiguous selection: layers 1 and 4 are the zigzag once layer 2 has moved up
  diagram_exchange lhs at 2
  run_tac do
    let ts ← suggested #["h"] { side := "lhs", layers := #[1, 4] }
    check (ts == #["diagram_rw lhs [h]", "diagram_rw lhs [h] at {1, 4}"]) s!"bicat set: {ts}"
  run_tac do
    let a : EditAction := { act "rewriteSet" "lhs" 0 0 with layers? := some #[1, 4] }
    step a #["h"] "diagram_rw lhs [h] at {1, 4}"
  diagram_close

/-- T0's palette on a bicategory goal: the registered `BicatAdjunction` law is offered for the
zigzag it matches, and only there. -/
example (adj : f ⊣ g) (x : g ⟶ g) :
    x ⊗≫ g ◁ adj.unit ⊗≫ adj.counit ▷ g ⊗≫ x = x ≫ x := by
  run_tac do
    let law := "diagram_rw lhs [Templates.BicatAdjunction.right_triangle]"
    let ts ← suggested #[] { side := "lhs", layers := #[2, 3] }
    check (ts == #[law, law ++ " at 2 3"]) s!"palette: {ts}"
    check ((← suggested #[] { side := "lhs", layers := #[1, 2] }).isEmpty) "no law at 1 2"
  diagram_rw lhs [Diagram.Templates.BicatAdjunction.right_triangle] at 2 3
  diagram_close

end Diagram.Tests.Widget.Bicat
