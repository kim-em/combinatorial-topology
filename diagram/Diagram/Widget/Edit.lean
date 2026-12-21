import Diagram.Widget.Scene

/-!
# Typed one-step edits for the diagram editor (U0 spike)

The client never sends code.  It sends an `EditAction` from a closed vocabulary; the server turns
it into exactly one tactic line (`diagram_rw …`, `diagram_exchange …`, `action_rw …`, …),
elaborates that line against the selected goal (in saved/restored state), and only then produces a
versioned LSP `TextDocumentEdit` inserting the line before the `diagram?` marker.

Rules are not sent by the client either: the action carries an *index* into the palette written
in the user's own marker `diagram? [rule₀, rule₁, …]`, and the server re-reads that marker from
its own copy of the document.

Everything in this file is independent of the RPC layer so it can be tested headlessly.
-/

namespace Diagram.Widget

open Lean Meta Elab Tactic

/-- Version of the edit protocol (`EditAction`, `EditRequest`, `EditResponse`). -/
def protocolVersion : Nat := 1

/-- A one-step edit, from a closed vocabulary.

* `exchange`: interchange layers `i` and `i+1` of `side`;
* `rewrite`: rewrite layers `i..j` of `side` with palette rule `rule` (reversed if `symm`);
* `collect`: (action mode) merge layers `i..j` into one scalar;
* `close`: replace the marker by the closing tactic. -/
structure EditAction where
  kind : String
  side : String
  i : Nat
  j : Nat
  rule : Nat
  symm : Bool
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- Render an action as one tactic line, given the palette of rule texts and the mode. -/
def EditAction.toTactic (a : EditAction) (mode : String) (rules : Array String) :
    Except String String := do
  unless a.side == "lhs" || a.side == "rhs" do throw s!"unknown side '{a.side}'"
  let pre := if mode == "action" then "action" else "diagram"
  match a.kind with
  | "exchange" =>
    unless 1 ≤ a.i do throw "layer indices start at 1"
    return s!"{pre}_exchange {a.side} at {a.i}"
  | "rewrite" =>
    unless 1 ≤ a.i ∧ a.i ≤ a.j do throw s!"bad layer range {a.i}..{a.j}"
    let some r := rules[a.rule]? | throw s!"no rule number {a.rule} in the palette"
    let arrow := if a.symm then "← " else ""
    return s!"{pre}_rw {a.side} [{arrow}{r}] at {a.i} {a.j}"
  | "collect" =>
    unless mode == "action" do throw "`collect` is only available for goals over an action"
    unless 1 ≤ a.i ∧ a.i ≤ a.j do throw s!"bad layer range {a.i}..{a.j}"
    return s!"action_collect {a.side} at {a.i} {a.j}"
  | "close" => return s!"{pre}_close"
  | k => throw s!"unknown action kind '{k}'"

/-! ## Checking a tactic line against a goal -/

/-- Result of elaborating one tactic line on a goal. -/
structure CheckResult where
  tactic : String
  ok : Bool
  error? : Option String := none
  /-- Scenes of the goals left after the step (empty when the step closes the goal). -/
  after : Array GoalScene := #[]
  deriving ToJson, FromJson, Inhabited, Repr

/-- Parse and run `text` as a tactic on `g` without changing the state.  Must be run in the
goal's `ContextInfo`. -/
def checkTactic (g : MVarId) (text : String) : TermElabM CheckResult := do
  let stx ← match Parser.runParserCategory (← getEnv) `tactic text "<diagram-widget>" with
    | .ok stx => pure stx
    | .error e => return { tactic := text, ok := false, error? := some s!"parse error: {e}" }
  withoutModifyingState do
    try
      let gs ← g.withContext do
        let gs ← Tactic.run g (Tactic.evalTactic stx)
        Term.synthesizeSyntheticMVarsNoPostponing
        pure gs
      let after ← (gs.toArray.zipIdx).mapM fun (g', k) => sceneOfGoal k g'
      return { tactic := text, ok := true, after }
    catch ex =>
      return { tactic := text, ok := false, error? := some (← ex.toMessageData.toString) }

/-- The tactic line for `a` on goal `g`, checked.  Fails (as `Except.error`) if the action is
not in the vocabulary, the palette index is wrong, or the step does not elaborate. -/
def planAction (g : MVarId) (rules : Array String) (a : EditAction) :
    TermElabM (Except String CheckResult) := do
  let mode := if (← actingCategory? g).isSome then "action" else "monoidal"
  match a.toTactic mode rules with
  | .error e => return .error e
  | .ok text =>
    let r ← checkTactic g text
    if a.kind == "close" && r.ok && !r.after.isEmpty then
      return .error s!"`{text}` leaves {r.after.size} goal(s)"
    return if r.ok then .ok r else .error (r.error?.getD "the step failed")

/-- Candidate actions for a selection of layers `i..j` on `side`: every palette rule in both
directions, the exchange (for a single layer), collection (action mode) and close.  Each
candidate is checked; only successful ones are returned with their after-scene. -/
def suggestActions (g : MVarId) (rules : Array String) (side : String) (i j : Nat) :
    TermElabM (Array (EditAction × CheckResult)) := do
  let mode := if (← actingCategory? g).isSome then "action" else "monoidal"
  let mut cands : Array EditAction := #[]
  if i == j then cands := cands.push { kind := "exchange", side, i, j, rule := 0, symm := false }
  for k in [:rules.size] do
    for symm in [false, true] do
      cands := cands.push { kind := "rewrite", side, i, j, rule := k, symm }
  if mode == "action" && i < j then
    cands := cands.push { kind := "collect", side, i, j, rule := 0, symm := false }
  cands := cands.push { kind := "close", side, i := 0, j := 0, rule := 0, symm := false }
  let mut out := #[]
  for a in cands do
    if let .ok r ← planAction g rules a then out := out.push (a, r)
  return out

/-! ## The marker `diagram? [rules]` -/

/-- `diagram? [r₀, r₁, …]` marks where the editor inserts steps and lists the rule palette.
It does nothing by itself; the goal stays open. -/
syntax (name := diagramEditorMarker) "diagram?" (" [" term,* "]")? : tactic

/-- Rule texts of a marker, as written in the source. -/
def markerRules (src : String) (stx : Syntax) : Array String :=
  match stx with
  | `(tactic| diagram? [$rs,*]) => rs.getElems.map fun r =>
      match r.raw.getPos?, r.raw.getTailPos? with
      | some b, some e => String.Pos.Raw.extract src b e
      | _, _ => r.raw.reprint.getD (toString r)
  | _ => #[]

/-- Parse a marker from its source text; returns its rule palette. -/
def parseMarker (env : Environment) (text : String) : Except String (Array String) := do
  let stx ← Parser.runParserCategory env `tactic text "<diagram-marker>"
  unless stx.isOfKind ``diagramEditorMarker do throw "not a `diagram?` marker"
  return markerRules text stx

/-! ## Text edits (LSP, UTF-16) -/

/-- Advance an LSP position over `s` (UTF-16 columns). -/
def advancePos (p : Lsp.Position) (s : String) : Lsp.Position :=
  s.foldl (init := p) fun p c =>
    if c == '\n' then { line := p.line + 1, character := 0 }
    else if c == '\r' then p
    else { p with character := p.character + (if c.val ≤ 0xFFFF then 1 else 2) }

/-- Convert an LSP position to a UTF-8 offset, failing if it is not a valid position of `text`. -/
def checkedUtf8Pos (text : FileMap) (p : Lsp.Position) : Except String String.Pos.Raw := do
  let nLines := text.positions.size - 1
  unless p.line < nLines ∨ (p.line == nLines ∧ p.character == 0) do
    throw s!"position {p.line}:{p.character} is outside the document"
  let u := text.lspPosToUtf8Pos p
  unless text.utf8PosToLspPos u == p do
    throw s!"position {p.line}:{p.character} is not a character boundary of the document"
  return u

/-- The source text in an LSP range. -/
def rangeText (text : FileMap) (r : Lsp.Range) : Except String String := do
  let b ← checkedUtf8Pos text r.start
  let e ← checkedUtf8Pos text r.end
  unless b ≤ e do throw "empty or reversed range"
  return String.Pos.Raw.extract text.source b e

/-- Whitespace before `p` on its line, or an error if the line has other text there. -/
def indentBefore (text : FileMap) (p : Lsp.Position) : Except String String := do
  let pre ← rangeText text { start := { line := p.line, character := 0 }, «end» := p }
  unless pre.all (· == ' ') do
    throw "put `diagram?` on its own line (only spaces may precede it)"
  return pre

/-- A planned edit: the LSP edit, the selection to make afterwards, and how to undo it. -/
structure PlannedEdit where
  protocol : Nat := protocolVersion
  tactic : String
  edit : Lsp.TextDocumentEdit
  /-- Where the marker is after the edit (the cursor is moved there so the panel follows). -/
  newSelection : Lsp.Range
  /-- The range the inserted text occupies after the edit, for `undo`. -/
  insertedRange : Lsp.Range
  insertedText : String
  deriving ToJson, FromJson

/-- Plan the insertion of `tac` as a new line before the marker at `marker` (or, if `replace`,
the replacement of the marker by `tac`).  `text` is the server's copy of the document at
version `version`; the edit is versioned so the editor refuses it on any other version. -/
def planTextEdit (uri : String) (version : Nat) (text : FileMap) (marker : Lsp.Range)
    (tac : String) (replace : Bool := false) : Except String PlannedEdit := do
  let indent ← indentBefore text marker.start
  let markerText ← rangeText text marker
  unless markerText.startsWith "diagram?" do throw "the marker range no longer holds `diagram?`"
  if tac.any (· == '\n') then throw "a step must be a single line"
  let doc : Lsp.VersionedTextDocumentIdentifier := { uri, version? := some version }
  if replace then
    let edit := { textDocument := doc, edits := #[{ range := marker, newText := tac }] }
    let stop := advancePos marker.start tac
    return { tactic := tac, edit, newSelection := ⟨stop, stop⟩,
             insertedRange := ⟨marker.start, stop⟩, insertedText := tac }
  -- keep the document's line ending (the editor does not normalise inserted text everywhere)
  let eol := if text.source.contains '\r' then "\r\n" else "\n"
  let newText := tac ++ eol ++ indent
  let at_ := marker.start
  let edit := { textDocument := doc, edits := #[{ range := ⟨at_, at_⟩, newText }] }
  let stop := advancePos at_ newText
  return { tactic := tac, edit, newSelection := ⟨stop, stop⟩,
           insertedRange := ⟨at_, stop⟩, insertedText := newText }

/-- Plan the undo of an insertion: delete `inserted` at `range`, provided the document still
holds exactly that text there. -/
def planUndo (uri : String) (version : Nat) (text : FileMap) (range : Lsp.Range)
    (inserted : String) : Except String Lsp.TextDocumentEdit := do
  let cur ← rangeText text range
  unless cur == inserted do
    throw "the document changed since the edit; use the editor's own undo"
  return { textDocument := { uri, version? := some version },
           edits := #[{ range, newText := "" }] }

/-- Apply the edits of a `TextDocumentEdit` to a string (for tests and the headless replay
harness).  Edits are applied from last to first, so ranges refer to the original text. -/
def applyTextEdit (src : String) (e : Lsp.TextDocumentEdit) : Except String String := do
  let mut s := src
  let sorted := e.edits.qsort fun a b =>
    a.range.start.line > b.range.start.line ||
    (a.range.start.line == b.range.start.line && a.range.start.character > b.range.start.character)
  for te in sorted do
    let fm := FileMap.ofString s
    let b ← checkedUtf8Pos fm te.range.start
    let stop ← checkedUtf8Pos fm te.range.end
    s := String.Pos.Raw.extract s 0 b ++ te.newText ++ String.Pos.Raw.extract s stop s.rawEndPos
  return s

end Diagram.Widget
