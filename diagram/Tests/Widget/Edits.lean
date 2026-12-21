import Diagram.Widget
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# U0 editor: headless tests of the scene builder and the edit planner

These run the same functions the RPC methods call (`sceneOfGoal`, `suggestActions`,
`planAction`, `planTextEdit`, `planUndo`), on the R3 and R4 goals of C0's spike, without any
server or frontend.  The end-to-end tests through a real Lean server and the real InfoView are in
`widget/test/` (see `docs-notes/U0-frontend.md`).
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Lean Elab Command Tactic Diagram.Widget

set_option linter.unusedTactic false

namespace Diagram.Tests.Widget

variable {C : Type} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The R3 palette, as a user would write it in `diagram? […]`. -/
def r3Rules : Array String :=
  #["IsComonHom.hom_comul f", "HopfObj.antipode_left B", "IsComonHom.hom_counit f"]

/-- Run one planned action for real on the main goal (what accepting the edit amounts to). -/
def step (a : EditAction) (rules : Array String) (expect : String) : TacticM Unit := do
  let g ← getMainGoal
  match ← planAction g rules a with
  | .error e => throwError "planAction failed: {e}"
  | .ok r =>
    unless r.tactic == expect do throwError "expected `{expect}`, planned `{r.tactic}`"
    let .ok stx := Parser.runParserCategory (← getEnv) `tactic r.tactic | throwError "parse"
    evalTactic stx

def act (kind side : String) (i j : Nat) (rule := 0) (symm := false) : EditAction :=
  { kind, side, i, j, rule, symm }

/-- R3, left branch: the scene, the candidates, and the whole proof driven by planned actions. -/
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  run_tac do
    let g ← getMainGoal
    let s ← sceneOfGoal 0 g
    guard (s.mode == "monoidal" && s.sides.size == 2)
    let lhs := s.sides[0]!
    guard (lhs.layers.map (·.label) == #["Δ", "f", "𝒮", "f", "μ"])
    guard (lhs.boundaries == #[#[0], #[1, 2], #[3, 2], #[4, 2], #[4, 5], #[6]])
    guard (lhs.layers[4]!.inputs == #[4, 5])
    guard (s.sides[1]!.layers.map (·.label) == #["ε", "η"])
    -- candidates for a single selected layer: only the (checked) exchange
    let cs ← suggestActions g r3Rules "lhs" 3 3
    guard (cs.map (·.2.tactic) == #["diagram_exchange lhs at 3"])
    -- the after-scene of the candidate is the exchanged diagram
    guard (cs[0]!.2.after[0]!.sides[0]!.layers.map (·.term) ==
      #["Δ", "f ▷ A", "B ◁ f", "𝒮 ▷ B", "μ"])
    -- refused actions: invalid move, bad palette index, unknown vocabulary
    guard ((← planAction g r3Rules (act "exchange" "lhs" 1 1)) matches .error _)
    guard ((← planAction g r3Rules (act "rewrite" "lhs" 1 3 (rule := 7))) matches .error _)
    guard ((← planAction g r3Rules (act "eval" "lhs" 1 1)) matches .error _)
    guard ((← planAction g r3Rules (act "exchange" "middle" 1 1)) matches .error _)
    guard ((← planAction g r3Rules (act "close" "lhs" 0 0)) matches .error _)
  -- the proof, built only from planned (checked) one-step edits
  run_tac step (act "exchange" "lhs" 3 3) r3Rules "diagram_exchange lhs at 3"
  run_tac do
    let cs ← suggestActions (← getMainGoal) r3Rules "lhs" 1 3
    guard (cs.map (·.2.tactic) == #["diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3"])
  run_tac (step (act "rewrite" "lhs" 1 3 (symm := true)) r3Rules
    "diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3")
  run_tac (step (act "rewrite" "lhs" 2 4 (rule := 1)) r3Rules
    "diagram_rw lhs [HopfObj.antipode_left B] at 2 4")
  run_tac (step (act "rewrite" "lhs" 1 2 (rule := 2)) r3Rules
    "diagram_rw lhs [IsComonHom.hom_counit f] at 1 2")
  run_tac do
    let cs ← suggestActions (← getMainGoal) r3Rules "lhs" 1 1
    guard (cs.any (·.2.tactic == "diagram_close"))
  run_tac step (act "close" "lhs" 0 0) r3Rules "diagram_close"

/-! ## R4: the action strand -/

section Action
open MonoidalLeftAction MonObj
variable {C D : Type} [Category C] [MonoidalCategory C] [Category D] [MonoidalLeftAction C D]
  {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

example (M : D) [ModObj B M] :
    μ ⊵ₗ M ≫ f ⊵ₗ M ≫ γ = (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ f ⊵ₗ M ≫ γ[B,M] := by
  run_tac do
    let g ← getMainGoal
    let s ← sceneOfGoal 0 g
    guard (s.mode == "action")
    let rhs := s.sides[1]!
    guard (rhs.layers.map (·.kind) == #["structural", "scalar", "atom", "scalar", "atom"])
    -- the `D`-strand is the rightmost wire of every boundary
    for b in rhs.boundaries do
      guard ((rhs.wires.find? (·.id == b.back!)).map (·.sort) == some "D")
    -- `αₗ` keeps its strands; `γ` consumes a `C`-wire and the `D`-strand
    guard (rhs.boundaries[0]! == rhs.boundaries[1]!)
    guard (rhs.layers[2]!.inputs.size == 2 && rhs.layers[2]!.outputs.size == 1)
    let cs ← suggestActions g #["ModObj.assoc_flip M"] "rhs" 3 3
    guard (cs.map (·.2.tactic) == #["action_exchange rhs at 3"])
  run_tac step (act "exchange" "rhs" 3 3) #["ModObj.assoc_flip M"] "action_exchange rhs at 3"
  run_tac (step (act "rewrite" "rhs" 4 5) #["ModObj.assoc_flip M"]
    "action_rw rhs [ModObj.assoc_flip M] at 4 5")
  run_tac step (act "collect" "rhs" 1 5) #[] "action_collect rhs at 1 5"
  run_tac step (act "collect" "lhs" 1 2) #[] "action_collect lhs at 1 2"
  -- edits inside a scalar region are not in the U0 vocabulary: ordinary text steps
  action_scalar_rw lhs [IsMonHom.mul_hom f] at 1 1 2
  action_scalar_exchange lhs at 1 1
  run_tac step (act "close" "lhs" 0 0) #[] "action_close"

end Action

/-! ## Text edits: UTF-16 positions, indentation, line endings, undo -/

def src₁ : String :=
  "example : x = y := by\n  -- 🎉 αβγ comment\n  diagram? [foo]\n  done\n"

/-- The marker is on line 2, columns 2..16. -/
def marker₁ : Lsp.Range := ⟨⟨2, 2⟩, ⟨2, 16⟩⟩

#guard (rangeText (FileMap.ofString src₁) marker₁) == .ok "diagram? [foo]"

#guard match planTextEdit "file:///t.lean" 7 (FileMap.ofString src₁) marker₁ "diagram_rw lhs [← h🎉] at 1 2" with
  | .ok e =>
    e.edit.textDocument.version? == some 7 &&
    applyTextEdit src₁ e.edit ==
      .ok "example : x = y := by\n  -- 🎉 αβγ comment\n  diagram_rw lhs [← h🎉] at 1 2\n  diagram? [foo]\n  done\n" &&
    -- the cursor follows the marker to the next line
    e.newSelection.start == ⟨3, 2⟩ &&
    -- undo restores the original text exactly
    (match applyTextEdit src₁ e.edit with
      | .ok s' => (planUndo "file:///t.lean" 8 (FileMap.ofString s') e.insertedRange e.insertedText).bind
          (applyTextEdit s') == .ok src₁
      | .error _ => false)
  | .error _ => false

-- An emoji counts two UTF-16 columns.
#guard advancePos ⟨0, 0⟩ "a🎉b" == ⟨0, 4⟩
#guard advancePos ⟨0, 3⟩ "αβ\nγ" == ⟨1, 1⟩

-- CRLF documents keep CRLF.
#guard match planTextEdit "u" 1 (FileMap.ofString "by\r\n  diagram?\r\n") ⟨⟨1, 2⟩, ⟨1, 10⟩⟩ "diagram_close" with
  | .ok e => applyTextEdit "by\r\n  diagram?\r\n" e.edit == .ok "by\r\n  diagram_close\r\n  diagram?\r\n"
  | .error _ => false

-- Refusals: a marker range that no longer holds the marker, text before the marker on its
-- line, a range past the end of the document, a position inside a surrogate pair, and an undo
-- after the inserted text was changed.
#guard (planTextEdit "u" 1 (FileMap.ofString src₁) ⟨⟨3, 2⟩, ⟨3, 6⟩⟩ "t").toOption.isNone
#guard (planTextEdit "u" 1 (FileMap.ofString "by diagram?\n") ⟨⟨0, 3⟩, ⟨0, 11⟩⟩ "t").toOption.isNone
#guard (planTextEdit "u" 1 (FileMap.ofString src₁) ⟨⟨9, 2⟩, ⟨9, 6⟩⟩ "t").toOption.isNone
#guard (rangeText (FileMap.ofString src₁) ⟨⟨1, 6⟩, ⟨1, 7⟩⟩).toOption.isNone
#guard (planUndo "u" 2 (FileMap.ofString src₁) ⟨⟨2, 2⟩, ⟨2, 16⟩⟩ "diagram? [bar]").toOption.isNone

-- The marker's palette is read from the source text, as written.
#eval show CommandElabM Unit from do
  unless (parseMarker (← getEnv) "diagram? [foo  x, HopfObj.antipode_left B]") ==
    .ok #["foo  x", "HopfObj.antipode_left B"] do throwError "palette"
  unless (parseMarker (← getEnv) "diagram?") == .ok #[] do throwError "empty palette"
  unless (parseMarker (← getEnv) "simp [foo]").toOption.isNone do throwError "not a marker"

end Diagram.Tests.Widget
