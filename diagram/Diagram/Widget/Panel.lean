module

public meta import Diagram.Widget.Edit
public import Diagram.Widget.Edit
public meta import Diagram.Widget.Reader
public import Diagram.Widget.Reader
public meta import Diagram.Widget.Replace
public import Diagram.Widget.Replace

/-!
# The diagram editor panel (U0 spike): RPC methods and widget module

Writing `diagram? [rule₀, rule₁, …]` as a tactic step shows the `DiagramPanel` in the InfoView
while the cursor is on it.  The panel renders the scene of each goal as an SVG string diagram,
lets the user select layers, asks the server for checked candidate steps, and inserts the chosen
step as one tactic line before the marker.  Written as a step of a `diagram conventional` block,
the marker inserts block steps instead (`MarkerProps.block`, `EditParams.block?`).

RPC methods (all take the panel's `goals`, so they run in the goals' own `ContextInfo`):

| method | request | result |
|---|---|---|
| `Diagram.Widget.rpcScene` | goals, marker range | `Scene` (schema `diagram.scene` v2) and palette |
| `Diagram.Widget.rpcSuggest` | goal, fingerprint, `Selection` | checked candidates with after-scenes |
| `Diagram.Widget.rpcPrepareEdit` | doc version, goal, fingerprint, marker, `EditAction` | `PlannedEdit` |
| `Diagram.Widget.rpcPrepareUndo` | inserted range and text | versioned deleting `TextDocumentEdit` |
| `Diagram.Widget.rpcProofSteps` | cursor position | `ProofView` (read-only, `Diagram.Widget.Reader`) |
| `Diagram.Widget.rpcReplaceBlock` | cursor position, section, first step | `Replacement`: a checked diagram-tactic script and its versioned edit (`Diagram.Widget.Replace`) |

Two widget modules share one bundle: `DiagramPanel` (the editor, shown by the `diagram?` marker)
and `DiagramReader` (the proof reader, opt-in with
`show_panel_widgets [Diagram.Widget.DiagramReader]`).  The bundle tells them apart by their
props (the reader has no `marker`).

Each request carries `protocol`; a mismatch is refused.  `rpcPrepareEdit` refuses a stale
document version, a goal whose fingerprint changed, and a marker range that no longer holds the
marker, and it re-elaborates the step before returning the edit.  The returned edit is versioned,
so the editor itself refuses it if the document changed in between.
-/

public meta section

namespace Diagram.Widget

open Lean Server Elab Meta

/-- Props saved by the marker; the panel also receives the standard `PanelWidgetProps`. -/
structure MarkerProps where
  marker : Lsp.Range
  /-- The marker is a step of a conventional block: the panel inserts block steps. -/
  block : Bool := false
  deriving ToJson, FromJson

/-- The scene document, with the information needed to request edits. -/
structure Scene where
  schema : String := sceneSchema
  version : Nat := sceneVersion
  protocol : Nat := protocolVersion
  uri : String
  docVersion : Nat
  /-- Rule palette from the marker, as written in the source (display only). -/
  palette : Array String
  /-- Number of laws of the template registry that the editor also offers. -/
  registryLaws : Nat := 0
  goals : Array GoalScene
  error? : Option String := none
  deriving ToJson, FromJson

structure SceneParams where
  protocol : Nat
  goals : Array Widget.InteractiveGoal
  marker : Lsp.Range
  deriving RpcEncodable

structure SuggestParams where
  protocol : Nat
  goals : Array Widget.InteractiveGoal
  marker : Lsp.Range
  goalIndex : Nat
  fingerprint : String
  selection : Selection
  /-- The marker is a step of a conventional block (`MarkerProps.block`): the candidates are block
  steps, checked as steps of the block (`blockCandidates`), including the block commands that have
  no tactic line.  Over an action the block steps are computed whenever the marker has a block
  header. -/
  block? : Option Bool := none
  deriving RpcEncodable

structure Candidate where
  action : EditAction
  result : CheckResult
  /-- The same step in the conventional block grammar (`EditAction.toBlockStep`; over an action,
  `actionBlockStep?`, checked as a step of the enclosing block), if it has one (and is not
  `close`, which a block already ends with). -/
  block? : Option String := none
  deriving ToJson, FromJson

/-- A rejected near miss (`Diagram.Widget.Edit`, "Rejected candidates"): the move, the line that
was checked (and its rendering as a block step, for display only), and why it fails.  The panel
shows it greyed out, with no Insert button; `rpcPrepareEdit` refuses it. -/
structure RejectedCandidate where
  action : EditAction
  tactic : String
  block? : Option String := none
  code : String
  message : String
  deriving ToJson, FromJson

structure SuggestResponse where
  candidates : Array Candidate
  /-- The rule candidates that do not check, with the reason (`docs/Syntax.md` §4 codes). -/
  rejected : Array RejectedCandidate := #[]
  error? : Option String := none
  deriving ToJson, FromJson

structure EditParams where
  protocol : Nat
  docVersion : Nat
  goals : Array Widget.InteractiveGoal
  marker : Lsp.Range
  goalIndex : Nat
  fingerprint : String
  action : EditAction
  /-- Insert the block step (`Candidate.block?`) instead of the tactic line. -/
  block? : Option Bool := none
  deriving RpcEncodable

structure UndoParams where
  protocol : Nat
  insertedRange : Lsp.Range
  insertedText : String
  deriving ToJson, FromJson

/-- Fail the request with an `invalidParams` error. -/
def reject {α} (msg : String) : RequestM α :=
  throw <| .invalidParams s!"diagram editor: {msg}"

def checkProtocol (p : Nat) : RequestM Unit := do
  unless p == protocolVersion do
    reject s!"protocol version {p} is not supported (server speaks {protocolVersion})"

/-- Read the palette from the server's copy of the marker. -/
def readPalette (doc : FileWorker.EditableDocument) (marker : Lsp.Range) (env : Environment) :
    Except String (Array String) := do
  let t ← rangeText doc.meta.text marker
  parseMarker env t

/-- Run `k` on goal `goalIndex` in its own context, with the rule table (marker rules from the
document, then the template registry) and the number of marker rules. -/
def withGoal {α} (goals : Array Widget.InteractiveGoal) (goalIndex : Nat) (marker : Lsp.Range)
    (k : MVarId → Array String → Nat → TermElabM α) : RequestM α := do
  let doc ← RequestM.readDoc
  let some g := goals[goalIndex]? | reject s!"no goal number {goalIndex}"
  let r ← g.ctx.val.runMetaM {} do
    match readPalette doc marker (← getEnv) with
    | .error e => return Except.error e
    | .ok rules =>
      let table ← g.mvarId.withContext (ruleTable rules)
      -- everything the request elaborates, not only the checked lines, runs without C2's
      -- auxiliary coherence lemmas (`withCheckOptions`): the palette's own trial rewrites too
      return .ok (← (withCheckOptions (k g.mvarId table rules.size)).run')
  match r with
  | .ok a => return a
  | .error e => reject e

/-- The block step of an action, for insertion before a marker inside a block.  `close` is
refused: the block already ends with it (delete the marker instead). -/
def blockStepOf (a : EditAction) (mode : String) (rules : Array String) : Except String String :=
  if a.kind == "close" then
    .error "the block already ends with `close`; delete the marker line to finish"
  else a.toBlockStep mode rules

/-- The header of the conventional block whose step is the marker, read from the server's copy
of the document and parsed (`blockHeader?`, `parseBlockHeader`). -/
def blockHeaderOf (text : FileMap) (marker : Lsp.Range) : MetaM (Option (Ident × Array Term)) := do
  let some hdr := blockHeader? text marker | return none
  return (parseBlockHeader (← getEnv) hdr).toOption

@[server_rpc_method]
def rpcScene (p : SceneParams) : RequestM (RequestTask Scene) := RequestM.asTask do
  checkProtocol p.protocol
  let doc ← RequestM.readDoc
  let mut palette := #[]
  let mut nLawsTotal := 0
  let mut error? := none
  let mut goals := #[]
  for h : k in [:p.goals.size] do
    let g := p.goals[k]
    let (s, pal, nLaws) ← g.ctx.val.runMetaM {} do
      let pal := readPalette doc p.marker (← getEnv)
      return (← sceneOfGoal k g.mvarId, pal, (← registryLaws).size)
    goals := goals.push s
    nLawsTotal := nLaws
    match pal with
    | .ok r => palette := r
    | .error e => error? := some e
  return { uri := doc.meta.uri, docVersion := doc.meta.version, palette, registryLaws := nLawsTotal, goals,
           error? }

@[server_rpc_method]
def rpcSuggest (p : SuggestParams) : RequestM (RequestTask SuggestResponse) := RequestM.asTask do
  checkProtocol p.protocol
  let doc ← RequestM.readDoc
  withGoal p.goals p.goalIndex p.marker fun g rules nMarker => do
    let fp ← goalFingerprint g
    if fp != p.fingerprint then
      return { candidates := #[], error? := some "the goal changed; refresh the scene" }
    let key := s!"{doc.meta.uri}@{doc.meta.version}@{p.marker.start.line}:{p.marker.start.character}#{p.goalIndex}"
    let all ← suggestAll g rules nMarker p.selection (cacheKey? := some key)
    let cs := all.checked
    let mode ← goalMode g
    -- inside a block, each block step is checked as a step of the enclosing block
    -- (`blockCandidates`); outside, the candidates are the tactic lines
    let hdr? ← if p.block?.getD false || mode == "action" then blockHeaderOf doc.meta.text p.marker
      else pure none
    let cands ← match hdr? with
      | some hdr => blockCandidates g hdr rules p.selection cs (cacheKey? := some key)
      | none =>
        pure <| cs.map fun (a, r) =>
          (a, r, if mode == "action" then none else blockStepOf a mode rules |>.toOption)
    -- a rejected move is displayed as the step it would be (inside a block: its most explicit
    -- rendering); it is not checked as such
    let rejected ← all.rejected.mapM fun (a, r, why) => do
      let block? ← if mode == "action" then
          pure (← actionBlockSteps g a rules).back?
        else if a.kind == "insert" then
          match ← resolveInsert g mode rules a with
          | .ok (a', rules') => pure (← g.withContext (monoidalBlockSteps g a' rules'))[0]?
          | .error _ => pure none
        else pure (a.toBlockStep mode rules).toOption
      -- inside a block, a rejected insertion that does not fit is explained by the block step's
      -- own coded error
      let why ← match hdr?, block?, a.kind with
        | some hdr, some t, "insert" =>
          if why.code != "select/no-match" then pure why else
          match ← runBlockStep g hdr t with
          | .error e => pure ((codedMessage? e).map (fun (code, m) =>
              ({ code, message := oneLine m } : Rejection)) |>.getD why)
          | .ok _ => pure why
        | _, _, _ => pure why
      return { action := a, tactic := r.tactic, block?, code := why.code, message := why.message :
               RejectedCandidate }
    return { candidates := cands.map (fun (a, r, b) => { action := a, result := r, block? := b }),
             rejected }

@[server_rpc_method]
def rpcPrepareEdit (p : EditParams) : RequestM (RequestTask PlannedEdit) := RequestM.asTask do
  checkProtocol p.protocol
  let doc ← RequestM.readDoc
  if doc.meta.version != p.docVersion then
    reject s!"stale document: the request was made for version {p.docVersion}, \
      the document is at version {doc.meta.version}"
  let block := p.block?.getD false
  let r ← withGoal p.goals p.goalIndex p.marker fun g rules _ => do
    let fp ← goalFingerprint g
    if fp != p.fingerprint then return .error "the goal changed since the scene was computed"
    unless block do
      return (← planAction g rules p.action).map (·.tactic)
    -- the block step, checked as a step of the enclosing block (`planBlockAction`)
    let hdr? ← blockHeaderOf doc.meta.text p.marker
    return (← planBlockAction g hdr? rules p.action).map (·.1)
  match r with
  | .error e => reject e
  | .ok text =>
    match planTextEdit doc.meta.uri doc.meta.version doc.meta.text p.marker text
        (replace := !block && p.action.kind == "close") with
    | .ok e => return e
    | .error e => reject e

@[server_rpc_method]
def rpcPrepareUndo (p : UndoParams) : RequestM (RequestTask Lsp.TextDocumentEdit) :=
  RequestM.asTask do
    checkProtocol p.protocol
    let doc ← RequestM.readDoc
    match planUndo doc.meta.uri doc.meta.version doc.meta.text p.insertedRange p.insertedText with
    | .ok e => return e
    | .error e => reject e

structure ProofStepsParams where
  protocol : Nat
  position : Lsp.Position
  deriving ToJson, FromJson

/-- The proof reader: the steps around the cursor with their diagrams (read-only). -/
@[server_rpc_method]
def rpcProofSteps (p : ProofStepsParams) : RequestM (RequestTask ProofView) := do
  checkProtocol p.protocol
  let doc ← RequestM.readDoc
  let text := doc.meta.text
  let pos := text.lspPosToUtf8Pos p.position
  RequestM.withWaitFindSnapAtPos p.position fun snap => do
    proofViewAt text snap.stx snap.infoTree pos

/-- Parameters of `rpcReplaceBlock`: the block from step `fromStep` to the end of section
`section` (innermost first, as in the `ProofView` at `position`). -/
structure ReplaceParams where
  protocol : Nat
  position : Lsp.Position
  «section» : Nat
  fromStep : Nat := 0
  deriving ToJson, FromJson

@[server_rpc_method]
def rpcReplaceBlock (p : ReplaceParams) : RequestM (RequestTask Replacement) := do
  checkProtocol p.protocol
  let doc ← RequestM.readDoc
  let text := doc.meta.text
  let pos := text.lspPosToUtf8Pos p.position
  RequestM.withWaitFindSnapAtPos p.position fun snap => do
    replacementAt doc.meta.uri doc.meta.version text snap.stx snap.infoTree pos p.«section»
      p.fromStep

/-- The panel. The bundle is built from `widget/src` and committed (see
`docs-notes/U0-frontend.md`); no Node is needed to use it. -/
@[widget_module]
def DiagramPanel : Widget.Module where
  javascript := include_str ".." / ".." / "widget" / "dist" / "diagramPanel.js"

/-- The proof reader panel: `show_panel_widgets [Diagram.Widget.DiagramReader]` shows, at any
cursor position inside a tactic block or `calc` chain, the diagrams before and after each step.
Same bundle as `DiagramPanel` (a distinct module, so a distinct hash). -/
@[widget_module]
def DiagramReader : Widget.Module where
  javascript := DiagramPanel.javascript ++ "\n// Diagram.Widget.DiagramReader\n"

/-- The marker shows the panel while the cursor is on it, and otherwise does nothing. -/
@[tactic diagramEditorMarker]
def evalDiagramEditorMarker : Tactic.Tactic := fun stx => do
  let some marker := (← getFileMap).lspRangeOfStx? stx | return
  Widget.savePanelWidgetInfo DiagramPanel.javascriptHash
    (pure <| toJson ({ marker } : MarkerProps)) stx

/-- The marker inside a conventional block: the same panel, inserting block steps. -/
@[tactic diagramBlockMarker]
def evalDiagramBlockMarker : Tactic.Tactic := fun stx => do
  let some marker := (← getFileMap).lspRangeOfStx? stx | return
  Widget.savePanelWidgetInfo DiagramPanel.javascriptHash
    (pure <| toJson ({ marker, block := true } : MarkerProps)) stx

end Diagram.Widget
