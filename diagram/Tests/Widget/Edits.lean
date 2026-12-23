import Diagram.Widget
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Diagram editor: headless tests of the scene builder and the edit planner

These run the same functions the RPC methods call (`sceneOfGoal`, `suggestFor`, `ruleTable`,
`planAction`, `planTextEdit`, `planUndo`), on the R1, R3 and R4 goals, without any server or
frontend.  The end-to-end tests through a real Lean server and the real InfoView are in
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

/-- An action inside scalar layer `k` of the left-hand side. -/
def sact (kind : String) (k i j : Nat) : EditAction :=
  { kind, side := "lhs", i, j, rule := 0, symm := false, scalar? := some k }

/-- Fail with a message unless `b`. -/
def check (b : Bool) (msg : String) : TacticM Unit := unless b do throwError "check failed: {msg}"

/-- The tactic texts suggested for a selection, with the full rule table (marker + registry). -/
def suggested (rules : Array String) (sel : Selection) : TacticM (Array String) := do
  let g ← getMainGoal
  let t ← g.withContext (ruleTable rules)
  return (← suggestFor g t rules.size sel).map (·.2.tactic)

/-- R3, left branch: the scene, the candidates, and the whole proof driven by planned actions. -/
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  run_tac do
    let g ← getMainGoal
    let s ← sceneOfGoal 0 g
    check (s.mode == "monoidal" && s.sides.size == 2) "line 60"
    let lhs := s.sides[0]!
    check (lhs.layers.map (·.label) == #["Δ", "f", "𝒮", "f", "μ"]) "line 62"
    check (lhs.boundaries == #[#[0], #[1, 2], #[3, 2], #[4, 2], #[4, 5], #[6]]) "line 63"
    check (lhs.layers[4]!.inputs == #[4, 5]) "line 64"
    check (s.sides[1]!.layers.map (·.label) == #["ε", "η"]) "line 65"
    -- candidates for a single selected layer: only the (checked) exchange
    let cs ← suggestActions g r3Rules "lhs" 3 3
    check (cs.map (·.2.tactic) == #["diagram_exchange lhs at 3"]) "line 68"
    -- the after-scene of the candidate is the exchanged diagram
    guard (cs[0]!.2.after[0]!.sides[0]!.layers.map (·.term) ==
      #["Δ", "f ▷ A", "B ◁ f", "𝒮 ▷ B", "μ"])
    -- refused actions: invalid move, bad palette index, unknown vocabulary
    guard ((← planAction g r3Rules (act "exchange" "lhs" 1 1)) matches .error _)
    guard ((← planAction g r3Rules (act "rewrite" "lhs" 1 3 (rule := 7))) matches .error _)
    guard ((← planAction g r3Rules (act "eval" "lhs" 1 1)) matches .error _)
    guard ((← planAction g r3Rules (act "exchange" "middle" 1 1)) matches .error _)
    guard ((← planAction g r3Rules (act "close" "lhs" 0 0)) matches .error _)
    -- a non-contiguous selection {1, 2, 4}: the set form and the named pattern
    let ts ← suggested r3Rules { side := "lhs", layers := #[1, 2, 4] }
    check (ts.take 2 == #["diagram_rw lhs [← IsComonHom.hom_comul f]",
      "diagram_rw lhs [← Templates.ComonHom.hom_comul]"] &&
      ts.contains "diagram_rw lhs [← IsComonHom.hom_comul f] at {1, 2, 4}") s!"set: {ts}"
    -- the literal view of a monoidal side maps its atoms to the canonical layers
    let some lit := lhs.structural? | failure
    check (lit.layers.filterMap (·.canon?) == #[1, 2, 3, 4, 5] && lit.error?.isNone) "line 84"
  -- the proof, built only from planned (checked) one-step edits
  run_tac step (act "exchange" "lhs" 3 3) r3Rules "diagram_exchange lhs at 3"
  run_tac do
    let cs ← suggestActions (← getMainGoal) r3Rules "lhs" 1 3
    -- the named pattern (no layer numbers) comes first, then the positional form
    guard (cs.map (·.2.tactic) == #["diagram_rw lhs [← IsComonHom.hom_comul f]",
      "diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3"])
    -- with the template registry, T0's palette also offers the registered law
    let ts ← suggested r3Rules { side := "lhs", layers := #[1, 2, 3] }
    check (ts.contains "diagram_rw lhs [← Templates.ComonHom.hom_comul] at 1 3") "line 94"
    -- a strand: insert an inverse pair on the wire below layer 1
    let ts ← suggested #["Iso.hom_inv_id (β_ A A)"] { side := "lhs", boundary? := some 1, wire? := some 0 }
    -- (the marker's rule first; after it, U4's insertion rules from the registry, all inserts)
    check (ts[0]? == some "diagram_insert lhs [← Iso.hom_inv_id (β_ A A)] at 1 wire 0" &&
      ts.all (·.startsWith "diagram_insert lhs [")) s!"line 97: {ts}"
  run_tac (step (act "rewrite" "lhs" 1 3 (symm := true)) r3Rules
    "diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3")
  run_tac (step (act "rewrite" "lhs" 2 4 (rule := 1)) r3Rules
    "diagram_rw lhs [HopfObj.antipode_left B] at 2 4")
  run_tac (step (act "rewrite" "lhs" 1 2 (rule := 2)) r3Rules
    "diagram_rw lhs [IsComonHom.hom_counit f] at 1 2")
  run_tac do
    let cs ← suggestActions (← getMainGoal) r3Rules "lhs" 1 1
    check (cs.any (·.2.tactic == "diagram_close")) "line 106"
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
    check (s.mode == "action") "line 121"
    let rhs := s.sides[1]!
    check (rhs.layers.map (·.kind) == #["structural", "scalar", "atom", "scalar", "atom"]) "line 123"
    -- the `D`-strand is the rightmost wire of every boundary
    for b in rhs.boundaries do
      check ((rhs.wires.find? (·.id == b.back!)).map (·.sort) == some "D") "line 126"
    -- `αₗ` keeps its strands; `γ` consumes a `C`-wire and the `D`-strand
    check (rhs.boundaries[0]! == rhs.boundaries[1]!) "line 128"
    check (rhs.layers[2]!.inputs.size == 2 && rhs.layers[2]!.outputs.size == 1) "line 129"
    let cs ← suggestActions g #["ModObj.assoc_flip M"] "rhs" 3 3
    check (cs.map (·.2.tactic) == #["action_exchange rhs at 3"]) "line 131"
  run_tac step (act "exchange" "rhs" 3 3) #["ModObj.assoc_flip M"] "action_exchange rhs at 3"
  run_tac (step (act "rewrite" "rhs" 4 5) #["ModObj.assoc_flip M"]
    "action_rw rhs [ModObj.assoc_flip M] at 4 5")
  run_tac step (act "collect" "rhs" 1 5) #[] "action_collect rhs at 1 5"
  run_tac step (act "collect" "lhs" 1 2) #[] "action_collect lhs at 1 2"
  -- the insides of the scalar regions are sub-diagrams with their own layer numbers
  run_tac do
    let s ← sceneOfGoal 0 (← getMainGoal)
    check (s.sides[0]!.scalars.map (·.layer) == #[1]) "line 140"
    check (s.sides[0]!.scalars[0]!.diagram.layers.map (·.label) == #["μ", "f"]) "line 141"
    check (s.sides[1]!.scalars[0]!.diagram.layers.map (·.label) == #["f", "f", "μ"]) "line 142"
    let ts ← suggested #["IsMonHom.mul_hom f"] { side := "lhs", layers := #[1, 2], scalar? := some 1 }
    -- the marker's rule first, then registered laws that rewrite the scalar's layers
    check (ts[0]? == some "action_scalar_rw lhs [IsMonHom.mul_hom f] at 1 1 2" &&
      ts.all (·.startsWith "action_scalar_rw lhs [")) s!"line 144: {ts}"
  run_tac step (sact "scalarRewrite" 1 1 2) #["IsMonHom.mul_hom f"] "action_scalar_rw lhs [IsMonHom.mul_hom f] at 1 1 2"
  run_tac do
    let ts ← suggested #[] { side := "lhs", layers := #[1], scalar? := some 1 }
    check (ts == #["action_scalar_exchange lhs at 1 1"]) "line 148"
  run_tac step (sact "scalarExchange" 1 1 1) #[] "action_scalar_exchange lhs at 1 1"
  run_tac step (act "close" "lhs" 0 0) #[] "action_close"

/-- U2: the literal view of an action side keeps the unit wires of the acting category (sort `U`):
`λₗ` is drawn as structure, the `D`-strand passes through it and `𝟙_ C` begins there. -/
example (M : D) (u : 𝟙_ C ⟶ A) : (λₗ M).inv ≫ u ⊵ₗ M = (λₗ M).inv ≫ u ⊵ₗ M := by
  run_tac do
    let s ← sceneOfGoal 0 (← getMainGoal)
    let some lit := s.sides[0]!.structural? | failure
    check (lit.error?.isNone) s!"action literal view: {lit.error?}"
    check (lit.layers.map (·.kind) == #["structural", "scalar"]) "action literal kinds"
    check (lit.wires.map (·.sort) == #["D", "U", "C"]) "action literal wires"
    check (lit.boundaries == #[#[0], #[1, 0], #[2, 0]]) s!"boundaries {lit.boundaries}"
    check (lit.layers.map (·.canon?) == #[some 1, some 2]) "canon"
  rfl

end Action

/-! ## C2's `including t`: an occurrence among several, named by a layer -/

example {X Y : C} (f f' : X ⟶ Y) (h : f = f') :
    f ▷ X ≫ Y ◁ f = f' ▷ X ≫ Y ◁ f := by
  run_tac do
    let ts ← suggested #["h"] { side := "lhs", layers := #[1] }
    check (ts.contains "diagram_rw lhs [h] including f ▷ X") s!"including: {ts}"
    check (!ts.any (·.endsWith "occ 1")) s!"no `occ` once named: {ts}"
    -- a client cannot name a layer the side does not display
    let bad := { act "pattern" "lhs" 0 0 with including? := some "f' ▷ X" }
    check ((← planAction (← getMainGoal) #["h"] bad) matches .error _) "foreign layer refused"
  run_tac
    step { act "pattern" "lhs" 0 0 with including? := some "f ▷ X" } #["h"]
      "diagram_rw lhs [h] including f ▷ X"
  diagram_close

/-! ## R1: structural visibility (unitors, associators, unit wires, crossings) -/

example (X : C) :
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) =
      ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ ((λ_ X).hom ▷ 𝟙_ C) := by
  run_tac do
    let s ← sceneOfGoal 0 (← getMainGoal)
    let lhs := s.sides[0]!
    let rhs := s.sides[1]!
    -- canonical view: `𝟙_` has no wire, so the braiding is a 1 → 1 box and the unitor vanishes
    check (lhs.layers.size == 1 && lhs.boundaries == #[#[0], #[1]] && lhs.layers[0]!.braid?.isNone) "line 164"
    -- literal view: two unit wires; the braiding crosses `X` and `𝟙_` (strands kept, permuted)
    let some lit := lhs.structural? | failure
    check (lit.wires.map (·.sort) == #["C", "U", "U"]) "line 167"
    check (lit.layers.map (·.kind) == #["atom", "structural"]) "line 168"
    check (lit.layers[0]!.braid? == some 1 && lit.layers[0]!.braidOver? == some "first") "line 169"
    check (lit.boundaries == #[#[0, 1, 2], #[1, 0, 2], #[0, 2]]) "line 170"
    check (lit.layers[0]!.canon? == some 1) "line 171"
    -- `λ_` ends a unit wire; the associators keep all strands
    let some litR := rhs.structural? | failure
    check (litR.layers.map (·.kind) == #["atom", "structural", "structural", "structural"]) "line 174"
    check (litR.boundaries == #[#[0, 1, 2], #[1, 0, 2], #[1, 0, 2], #[1, 0, 2], #[0, 2]]) "line 175"
  simp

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
