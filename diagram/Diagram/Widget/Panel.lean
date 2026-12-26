module

public meta import Diagram.Widget.Edit
public import Diagram.Widget.Edit
public meta import Diagram.Widget.Snapshot
public import Diagram.Widget.Snapshot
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
the marker inserts block steps instead (`MarkerProps.block`, `SceneParams.block?`).

RPC methods (protocol 3).  `rpcScene` checks the panel's `goals` against the goals of the
server's current elaboration at the marker and stores the latter, each in its own `ContextInfo`,
under a server-owned snapshot token (`Diagram.Widget.Snapshot`); the requests that preview or edit
present the token and run in the stored contexts.

| method | request | result |
|---|---|---|
| `Diagram.Widget.rpcScene` | goals, marker range, `block` | `Scene` (schema `diagram.scene` v2), palette and `snapshot` token |
| `Diagram.Widget.rpcSuggest` | `snapshot`, goal index, `Selection` | checked candidates with after-scenes |
| `Diagram.Widget.rpcPrepareEdit` | `snapshot`, doc version, goal index, `EditAction` | `PlannedEdit` |
| `Diagram.Widget.rpcPrepareUndo` | inserted range and text | versioned deleting `TextDocumentEdit` |
| `Diagram.Widget.rpcProofSteps` | cursor position | `ProofView` (read-only, `Diagram.Widget.Reader`) and `snapshot` token |
| `Diagram.Widget.rpcReplaceBlock` | `snapshot` (of the reader), section, first step | `Replacement`: a checked diagram-tactic script and its versioned edit (`Diagram.Widget.Replace`) |

Two widget modules share one bundle: `DiagramPanel` (the editor, shown by the `diagram?` marker)
and `DiagramReader` (the proof reader, opt-in with
`show_panel_widgets [Diagram.Widget.DiagramReader]`).  The bundle tells them apart by their
props (the reader has no `marker`).

Each request carries `protocol`; a mismatch is refused, and so is a payload that does not decode
(`decode/version`).  `rpcScene` refuses goals that are not those of the current elaboration at
the marker (`select/stale`), and a marker range that does not hold the marker.  `rpcSuggest` and
`rpcPrepareEdit` refuse an unknown or expired token (`select/stale`) and a token of another
document version (`edit/stale-version`); the panel then requests a new view and edits nothing.
`rpcPrepareEdit` re-elaborates the step before returning the edit, and the returned edit is
versioned, so the editor itself refuses it if the document changed in between, and an answer
computed while the document changed is dropped (`limit/cancelled`, `checkNotEdited`).  A document
whose file cannot be written is marked in the scene and the proof view (`readOnly?`), and its edits
are refused (`edit/out-of-range`, `checkWritable`).  Every refusal is coded,
`diagram [<code>]: <message>`.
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
  /-- The server-owned token of this view (`Diagram.Widget.Snapshot`), presented by every
  preview and edit request. -/
  snapshot : String := ""
  /-- Why the document cannot be edited, if it cannot (`readOnlyReason?`): the panel says so
  before any click, still checks and shows moves, and offers no Insert. -/
  readOnly? : Option String := none
  deriving ToJson, FromJson

structure SceneParams where
  protocol : Nat
  goals : Array Widget.InteractiveGoal
  marker : Lsp.Range
  /-- The marker is a step of a conventional block (`MarkerProps.block`): the candidates are block
  steps, checked as steps of the block (`blockCandidates`), including the block commands that have
  no tactic line, and the edits insert block steps.  Over an action the block steps are computed
  whenever the marker has a block header. -/
  block? : Option Bool := none
  deriving RpcEncodable

structure SuggestParams where
  protocol : Nat
  snapshot : String
  goalIndex : Nat
  selection : Selection
  deriving ToJson, FromJson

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

/-- An edit request.  Inside a block (the snapshot's `block`) the block step
(`Candidate.block?`) is inserted instead of the tactic line. -/
structure EditParams where
  protocol : Nat
  snapshot : String
  docVersion : Nat
  goalIndex : Nat
  action : EditAction
  deriving ToJson, FromJson

structure UndoParams where
  protocol : Nat
  insertedRange : Lsp.Range
  insertedText : String
  deriving ToJson, FromJson

/-- Read the palette from the server's copy of the marker. -/
def readPalette (doc : FileWorker.EditableDocument) (marker : Lsp.Range) (env : Environment) :
    Except String (Array String) := do
  let t ← rangeText doc.meta.text marker
  parseMarker env t

/-- Run `k` on goal `goalIndex` of a snapshot, in the goal's own stored context, with the rule
table (marker rules from the document, then the template registry) and the number of marker
rules.  The snapshot's goal must still have the fingerprint it was shown with. -/
def withGoal {α} (snap : Snapshot) (goalIndex : Nat)
    (k : MVarId → Array String → Nat → TermElabM α) : RequestM α := do
  let doc ← RequestM.readDoc
  let (ci, g) ← match snap.goal goalIndex with
    | .ok g => pure g
    | .error e => throw <| .invalidParams e
  let r ← ci.runMetaM {} do
    if (← goalFingerprint g) != snap.fingerprints[goalIndex]?.getD "" then
      return Except.error <| codedText "select/stale" "the goal changed since the view was made"
    match readPalette doc snap.range (← getEnv) with
    | .error e => return Except.error <| codedText "edit/out-of-range" e
    | .ok rules =>
      -- an exception (for example a selection outside the goal) is a coded refusal too
      try
        let table ← g.withContext (ruleTable rules)
        -- everything the request elaborates, not only the checked lines, runs without C2's
        -- auxiliary coherence lemmas (`withCheckOptions`): the palette's own trial rewrites too
        return .ok (← (withCheckOptions (k g table rules.size)).run')
      catch ex =>
        let m ← ex.toMessageData.toString
        let rj := classifyError "" m
        return .error (codedText rj.code rj.message)
  match r with
  | .ok a => return a
  | .error e => throw <| .invalidParams e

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

/-- The marker range must hold the marker (`edit/out-of-range`). -/
def checkMarker (text : FileMap) (marker : Lsp.Range) : Except String Unit :=
  match rangeText text marker with
  | .ok t => unless t.startsWith "diagram?" do
      throw <| codedText "edit/out-of-range" "the marker range does not hold `diagram?`"
  | .error e => throw <| codedText "edit/out-of-range" s!"the marker range: {e}"

/-- The goals of the server's current elaboration at `pos`, each in its own context, as the
InfoView computes them (`Lean.Server.FileWorker.getInteractiveGoals`). -/
def currentGoals (rs : List GoalsAtResult) : Array (ContextInfo × MVarId) := Id.run do
  let mut out := #[]
  for { ctxInfo := ci, tacticInfo := ti, useAfter, .. } in rs do
    let ci := { ci with mctx := if useAfter then ti.mctxAfter else ti.mctxBefore }
    for g in if useAfter then ti.goalsAfter else ti.goalsBefore do
      out := out.push (ci, g)
  return out

/-- The goals sent by the panel must be the goals of the current elaboration at the marker: the
same metavariables with the same statements (`select/stale` otherwise, for instance when the
InfoView still shows the goals of a version before a manual edit). -/
def checkCurrent (sent : Array Widget.InteractiveGoal) (cur : Array (ContextInfo × MVarId))
    (version : Nat) : IO (Except String (Array String)) := do
  let stale := Except.error <| codedText "select/stale" s!"the goals shown are not those of the \
    current elaboration of the document (version {version}) at the marker: wait for the new goals"
  unless sent.size == cur.size do return stale
  let mut fps := #[]
  for (g, (ci, m)) in sent.zip cur do
    let fp ← ci.runMetaM {} (goalFingerprint m)
    let fp' ← g.ctx.val.runMetaM {} (goalFingerprint g.mvarId)
    unless g.mvarId == m && fp == fp' do return stale
    fps := fps.push fp
  return .ok fps

@[server_rpc_method]
def rpcScene (p : Payload SceneParams) : RequestM (RequestTask Scene) := do
  let p ← p.get "rpcScene"
  let doc ← RequestM.readDoc
  if let .error e := checkMarker doc.meta.text p.marker then throw <| .invalidParams e
  -- inside the marker, where the InfoView's cursor is
  let at_ := doc.meta.text.lspPosToUtf8Pos
    { p.marker.start with character := p.marker.start.character + 1 }
  RequestM.mapTaskCostly (FileWorker.findGoalsAt? doc at_) fun rs? => do
  let cur := currentGoals (rs?.getD [])
  let fingerprints ← match ← checkCurrent p.goals cur doc.meta.version with
    | .ok fps => pure fps
    | .error e => throw <| .invalidParams e
  let mut palette := #[]
  let mut nLawsTotal := 0
  let mut error? := none
  let mut goals := #[]
  for h : k in [:cur.size] do
    let (ci, g) := cur[k]
    let (s, pal, nLaws) ← ci.runMetaM {} do
      let pal := readPalette doc p.marker (← getEnv)
      return (← sceneOfGoal k g, pal, (← registryLaws).size)
    goals := goals.push s
    nLawsTotal := nLaws
    match pal with
    | .ok r => palette := r
    | .error e => error? := some e
  let snapshot ← storeSnapshot
    { kind := "editor", uri := doc.meta.uri, docVersion := doc.meta.version, range := p.marker,
      block := p.block?.getD false, goals := cur, fingerprints }
  return { uri := doc.meta.uri, docVersion := doc.meta.version, palette, registryLaws := nLawsTotal, goals,
           error?, snapshot, readOnly? := ← readOnlyReason? doc.meta.uri }

@[server_rpc_method]
def rpcSuggest (p : Payload SuggestParams) : RequestM (RequestTask SuggestResponse) := RequestM.asTask do
  let p ← p.get "rpcSuggest"
  let doc ← RequestM.readDoc
  let snap ← snapshotOf p.snapshot "editor"
  let marker := snap.range
  let resp ← withGoal snap p.goalIndex fun g rules nMarker => do
    let key := s!"{doc.meta.uri}@{doc.meta.version}@{marker.start.line}:{marker.start.character}#{p.goalIndex}"
    let all ← suggestAll g rules nMarker p.selection (cacheKey? := some key)
    let cs := all.checked
    let mode ← goalMode g
    -- inside a block, each block step is checked as a step of the enclosing block
    -- (`blockCandidates`); outside, the candidates are the tactic lines
    let hdr? ← if snap.block || mode == "action" then blockHeaderOf doc.meta.text marker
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
  -- moves checked against the version the request was made for are not shown for a newer one
  holdUntilEdit snap
  checkNotEdited "the check of the moves"
  return resp

/-- The line that runs `tac` on goal `k` (0-based) of the goals at the marker: `tac` itself on the
main goal, `on_goal k+1 => tac` on another, so the other goals are untouched.  (`close` of the
main goal replaces the marker; of another goal it is inserted, since the marker still has goals
to show.) -/
def lineForGoal (k : Nat) (tac : String) : String :=
  if k == 0 then tac else s!"on_goal {k + 1} => {tac}"

@[server_rpc_method]
def rpcPrepareEdit (p : Payload EditParams) : RequestM (RequestTask PlannedEdit) := RequestM.asTask do
  let p ← p.get "rpcPrepareEdit"
  let doc ← RequestM.readDoc
  if doc.meta.version != p.docVersion then
    reject "edit/stale-version" s!"stale document: the request was made for version \
      {p.docVersion}, the document is at version {doc.meta.version}; nothing was edited"
  let snap ← snapshotOf p.snapshot "editor"
  checkWritable doc.meta.uri
  let block := snap.block
  let r ← withGoal snap p.goalIndex fun g rules _ => do
    unless block do
      return (← planAction g rules p.action).map (lineForGoal p.goalIndex ·.tactic)
    -- the block step, checked as a step of the enclosing block (`planBlockAction`)
    let hdr? ← blockHeaderOf doc.meta.text snap.range
    return (← planBlockAction g hdr? rules p.action).map (·.1)
  match r with
  | .error e =>
    let rj := classifyError p.action.kind e
    reject rj.code rj.message
  | .ok text =>
    -- the step was checked against the version the request was made for
    holdUntilEdit snap
    checkNotEdited "the check of the step"
    match planTextEdit doc.meta.uri doc.meta.version doc.meta.text snap.range text
        (replace := !block && p.action.kind == "close" && p.goalIndex == 0) with
    | .ok e => return e
    | .error e => reject "edit/out-of-range" e

@[server_rpc_method]
def rpcPrepareUndo (p : Payload UndoParams) : RequestM (RequestTask Lsp.TextDocumentEdit) :=
  RequestM.asTask do
    let p ← p.get "rpcPrepareUndo"
    let doc ← RequestM.readDoc
    checkWritable doc.meta.uri
    match planUndo doc.meta.uri doc.meta.version doc.meta.text p.insertedRange p.insertedText with
    | .ok e => return e
    | .error e => reject "edit/out-of-range" e

structure ProofStepsParams where
  protocol : Nat
  position : Lsp.Position
  deriving ToJson, FromJson

/-- The proof reader: the steps around the cursor with their diagrams (read-only), and the token
that `rpcReplaceBlock` presents. -/
@[server_rpc_method]
def rpcProofSteps (p : Payload ProofStepsParams) : RequestM (RequestTask ProofView) := do
  let p ← p.get "rpcProofSteps"
  let doc ← RequestM.readDoc
  let text := doc.meta.text
  if let .error e := checkedUtf8Pos text p.position then reject "select/out-of-range" e
  let pos := text.lspPosToUtf8Pos p.position
  RequestM.withWaitFindSnapAtPos p.position fun snap => do
    let v ← proofViewAt text snap.stx snap.infoTree pos
    let view : Snapshot :=
      { kind := "reader", uri := doc.meta.uri, docVersion := doc.meta.version,
        range := ⟨p.position, p.position⟩ }
    let snapshot ← storeSnapshot view
    return { v with snapshot, readOnly? := ← readOnlyReason? doc.meta.uri }

/-- Parameters of `rpcReplaceBlock`: the block from step `fromStep` to the end of section
`section` (innermost first, as in the `ProofView` of the reader token `snapshot`). -/
structure ReplaceParams where
  protocol : Nat
  snapshot : String
  «section» : Nat
  fromStep : Nat := 0
  deriving ToJson, FromJson

@[server_rpc_method]
def rpcReplaceBlock (p : Payload ReplaceParams) : RequestM (RequestTask Replacement) := do
  let p ← p.get "rpcReplaceBlock"
  let doc ← RequestM.readDoc
  let view ← snapshotOf p.snapshot "reader"
  let position := view.range.start
  let text := doc.meta.text
  let pos := text.lspPosToUtf8Pos position
  RequestM.withWaitFindSnapAtPos position fun snap => do
    let r ← replacementAt doc.meta.uri doc.meta.version text snap.stx snap.infoTree pos p.«section»
      p.fromStep
    checkNotEdited "the search for a replacement"
    -- a read-only document gets the script (to copy) but no edit
    if (← readOnlyReason? doc.meta.uri).isSome then return { r with edit? := none } else return r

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
