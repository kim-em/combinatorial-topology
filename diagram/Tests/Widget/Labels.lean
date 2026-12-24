import Diagram.Widget
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Diagram editor: duplicate display names and long Unicode labels (headless)

PLAN §11.2 *Editor integrity*, "duplicate names, long Unicode".  The same goals as the harness
fixture `widget/test/fixtures/Labels.lean`, through the functions the RPC methods call
(`sceneOfGoal`, `suggestAll`, `planAction`, `planTextEdit`, `planUndo`).

* Two atoms displayed alike (`e (X := A)` and `e (X := B)`, both `e`): the scene keeps them as two
  layers with the same label; the moves on each name the occurrence (`occ 1`, `occ 2`) or the
  layers, never the displayed term alone; a rule that fits only one of them is offered on that one
  and refused on the other; and each move rewrites the occurrence that was selected.
* A long label with characters outside the Basic Multilingual Plane and a rule named with CJK
  characters and an emoji: the scene carries them whole, the move names the rule as written, and
  the planned edit and its undo count UTF-16 units.
-/

open CategoryTheory MonoidalCategory
open Lean Elab Command Tactic Diagram.Widget

set_option linter.unusedTactic false

namespace Diagram.Tests.Widget.Labels

variable {C : Type} [Category C] [MonoidalCategory C]

def check (b : Bool) (msg : String) : TacticM Unit := unless b do throwError "check failed: {msg}"

/-- The checked and the rejected lines for a selection of layers of `side`. -/
def moves (rules : Array String) (side : String) (ls : Array Nat) :
    TacticM (Array String × Array (String × String)) := do
  let g ← getMainGoal
  let t ← g.withContext (ruleTable rules)
  let all ← suggestAll g t rules.size { side, layers := ls }
  return (all.checked.map (·.2.tactic), all.rejected.map fun (_, r, w) => (r.tactic, w.code))

/-- Run a line on the main goal, as accepting its edit does. -/
def run (line : String) : TacticM Unit := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic line | throwError "parse {line}"
  evalTactic stx

/-- The displayed terms of the left-hand side of the main goal. -/
def lhsTerms : TacticM (Array String) := do
  return (← sceneOfGoal 0 (← getMainGoal)).sides[0]!.layers.map (·.term)

def dupRules : Array String := #["hA", "he"]

/-- Duplicate display names. -/
example {A B : C} (e : ∀ {X : C}, X ⟶ X) (g : A ⟶ B)
    (hA : e (X := A) = 𝟙 A) (he : ∀ X : C, e (X := X) = 𝟙 X) :
    e ≫ g ≫ e = g := by
  run_tac do
    let s ← sceneOfGoal 0 (← getMainGoal)
    check (s.sides[0]!.layers.map (·.label) == #["e", "g", "e"]) "two layers labelled e"
    -- the first `e`: both rules, by occurrence or by layers
    let (c1, r1) ← moves dupRules "lhs" #[1]
    check (c1 == #["diagram_rw lhs [hA]", "diagram_rw lhs [he] occ 1",
      "diagram_rw lhs [hA] at 1 1", "diagram_rw lhs [he] at 1 1"]) s!"layer 1: {c1}"
    check r1.isEmpty "nothing rejected on layer 1"
    -- the second `e`: `he` by its second occurrence; `hA` (for the object `A`) does not match
    let (c3, r3) ← moves dupRules "lhs" #[3]
    check (c3 == #["diagram_rw lhs [he] occ 2", "diagram_rw lhs [he] at 3 3"]) s!"layer 3: {c3}"
    check (r3 == #[("diagram_rw lhs [hA] at 3 3", "select/no-match")]) s!"layer 3 rejected: {r3}"
    -- no line names an occurrence by the displayed term `e`, which both share
    check (!(c1 ++ c3).any (fun t => (t.splitOn "including").length > 1)) "no `including e`"
  -- `occ 2` rewrites the second `e`: the first one stays
  run_tac do
    run "diagram_rw lhs [he] occ 2"
    check ((← lhsTerms) == #["e", "g"]) "occ 2 rewrote the second e"
  run_tac do
    let (c, _) ← moves dupRules "lhs" #[1]
    check (c.contains "diagram_rw lhs [hA]") s!"then layer 1: {c}"
    run "diagram_rw lhs [hA]"
  diagram_close

/-- The first occurrence, by its layers: the second `e` stays. -/
example {A B : C} (e : ∀ {X : C}, X ⟶ X) (g : A ⟶ B)
    (he : ∀ X : C, e (X := X) = 𝟙 X) :
    e ≫ g ≫ e = g := by
  run_tac do
    run "diagram_rw lhs [he] at 1 1"
    check ((← lhsTerms) == #["g", "e"]) "at 1 1 rewrote the first e"
  diagram_rw lhs [he] occ 1
  diagram_close

/-- Long Unicode labels. -/
example {A B : C} (𝓐𝓵𝓹𝓱𝓪_𝔟𝔢𝔱𝔞_ℂℍ_αβγδεζηθικμνξοπρστυφχψω_über : A ⟶ B) («逆向きの射» : B ⟶ A)
    («長い名前🙂» : 𝓐𝓵𝓹𝓱𝓪_𝔟𝔢𝔱𝔞_ℂℍ_αβγδεζηθικμνξοπρστυφχψω_über ≫ «逆向きの射» = 𝟙 A) :
    𝓐𝓵𝓹𝓱𝓪_𝔟𝔢𝔱𝔞_ℂℍ_αβγδεζηθικμνξοπρστυφχψω_über ≫ «逆向きの射» = 𝟙 A := by
  run_tac do
    let s ← sceneOfGoal 0 (← getMainGoal)
    check (s.sides[0]!.layers.map (·.label) == #["𝓐𝓵𝓹𝓱𝓪_𝔟𝔢𝔱𝔞_ℂℍ_αβγδεζηθικμνξοπρστυφχψω_über", "«逆向きの射»"])
      "the long label is whole"
    let (c, _) ← moves #["«長い名前🙂»"] "lhs" #[1, 2]
    check (c == #["diagram_rw lhs [«長い名前🙂»]", "diagram_rw lhs [«長い名前🙂»] at 1 2"]) s!"{c}"
    run "diagram_rw lhs [«長い名前🙂»]"
  diagram_close

/-! The planned edit of a line with the long names, and its undo: UTF-16 positions. -/

def longLine : String := "diagram_rw lhs [«長い名前🙂»] at 1 2 -- 𝓐𝓵𝓹𝓱𝓪_𝔟𝔢𝔱𝔞"
def longSrc : String := "example : True := by\n  diagram? [«長い名前🙂»]\n  trivial\n"
def longMarker : Lsp.Range := ⟨⟨1, 2⟩, ⟨1, 10⟩⟩

-- `longLine` has 45 characters and 55 UTF-16 units (10 characters outside the BMP)
#guard longLine.length == 45 && (longLine.toList.map fun c => if c.val ≤ 0xFFFF then 1 else 2).sum == 55

#guard match planTextEdit "file:///l.lean" 3 (FileMap.ofString longSrc) longMarker longLine with
  | .ok e =>
    applyTextEdit longSrc e.edit ==
      .ok ("example : True := by\n  " ++ longLine ++ "\n  diagram? [«長い名前🙂»]\n  trivial\n") &&
    -- the cursor follows the marker to the next line, at the same UTF-16 column
    e.newSelection.start == ⟨2, 2⟩ &&
    -- the text at the inserted range, read with UTF-16 positions, is the inserted text
    (match applyTextEdit longSrc e.edit with
      | .ok s' => rangeText (FileMap.ofString s') e.insertedRange == .ok e.insertedText &&
          (planUndo "file:///l.lean" 4 (FileMap.ofString s') e.insertedRange e.insertedText).bind
            (applyTextEdit s') == .ok longSrc
      | .error _ => false)
  | .error _ => false

-- the end of the inserted line is at UTF-16 column 2 + 55 on line 1
#guard advancePos ⟨1, 2⟩ longLine == ⟨1, 57⟩

end Diagram.Tests.Widget.Labels
