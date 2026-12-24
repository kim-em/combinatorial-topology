module

public meta import Diagram.Widget.View
public import Diagram.Widget.View

/-!
# Internal-mode editing from the n-dimensional viewer (M3)

`diagram? internal using P` followed by steps is the editor form of an internal block
(`diagram internal using P`, `docs/Syntax.md`). It runs the same steps with the same elaborator
(`Diagram.Tactic.Internal.runInternalBlock`). When the steps do not end with `finish`, it leaves
the goal open, exactly as the conventional marker `diagram?` does. It shows the current cell in
the viewer (`DiagramView`) with an editing box.

Picking an occurrence in any view (an SVG slice, a frame, a movie frame or the 3D id buffer)
asks the server for the moves at that occurrence (`rpcInternalSuggest`).

- **Attach.** A move is `attach g at b [#k]` (insert a generator).
  - It is offered for every generator `g` and every embedding of `g`'s matching boundary into
    boundary `b` of the current cell whose image contains the picked point.
  - The picked point must lie in the bottom (`source`) or top (`target`) slice.
  - Each candidate is checked with the functions the tactic runs (`attachEmbeddings`, `attach`,
    `Diag.check`). `#k` is the tactic's own 1-based index into the same embedding list, so the
    inserted line names exactly the picked occurrence.
- **Close.** When the current target is the goal's target, `finish t` is offered. It turns the
  marker into `diagram`.

`rpcInternalEdit` takes the view token, the occurrence and the index of a candidate (never
text from the client). It recomputes the candidate and returns a versioned `TextDocumentEdit`
that appends the step to the block. The document then re-elaborates, and the real elaborator
rechecks the whole block.

- **Contract, expand.** At a point of the top (`target`) or bottom (`source`) slice, the
  homotopy moves `contract at b …` and `expand at b …` (K4, K5) whose location contains the
  point are offered (`Diagram.Internal.Moves.movesAt`): every prefix of the point's coordinates
  in that boundary is a path, contractions of the intervals whose singular range contains the
  next coordinate or has it as a regular end, and expansions at the next two coordinates.
  Every prefix is tried, regular heights included (a contraction inside a regular slice is a
  move), so a pick costs up to one contraction search per dimension, each over the intervals
  meeting the coordinate, with the typing gate on every one that passes its checker. A contraction of two cospans that
  is refused without a bias is offered with each bias that makes it pass. `smooth` is offered
  next to the plain move only where it changes the result: a top-level contraction whose
  smoothed cell differs, and the smoothed expansions through a path that are not plain
  candidates. Only moves that pass
  the gate the tactic runs (checker, `Diag.check`, typing gate `checkLocalF`) are listed, each
  with its `#k` when an expansion has several checked candidates.
-/

public meta section

namespace Diagram.Widget

open Lean Server Elab Meta Tactic
open Diagram.Core Diagram.Internal

/-- The editor form of an internal block. -/
syntax (name := diagramInternalMarker) "diagram?" &"internal" " using " ident
  ppIndent(many1Indent(ppLine diagramInternalStep)) : tactic

/-- The editing context of a view: where the block is, and the goal's target. -/
structure InternalEditCtx where
  /-- The range of the `diagram?` token. -/
  marker : Lsp.Range
  /-- The end of the last step: new steps go after it. -/
  insertAt : Lsp.Position
  /-- The column of the steps. -/
  indent : Nat
  /-- The dimension `n` of the boundaries (the cell has dimension `n + 1`). -/
  n : Nat
  /-- The goal's target, and the text of `finish`'s argument if it prints on one short line. -/
  goalTgt : Diag n
  closeText? : Option String
  closed : Bool
  /-- The presentation, for the homotopy moves (their typing gate needs it); without it only
  `attach` and `finish` are offered. -/
  P? : Option CheckedPres := none
  /-- The source text up to the end of the block, as elaborated: the view is refused
  (`select/stale`) once the document's text there differs. -/
  stamp : SourceStamp := default

/-- Edit contexts, by view token (bounded like the view store). -/
initialize editStore : IO.Ref (Array (Nat × InternalEditCtx)) ← IO.mkRef #[]

def storeEdit (token : Nat) (c : InternalEditCtx) : IO Unit :=
  editStore.modify fun a =>
    let a := a.push (token, c)
    if a.size > maxViews then a.extract (a.size - maxViews) a.size else a

def lookupEdit (token : Nat) : IO (Option InternalEditCtx) := do
  return ((← editStore.get).find? (·.1 == token)).map (·.2)

/-- Props of the editing viewer. -/
structure EditViewProps where
  view : Nat
  title : String
  dim : Nat
  /-- Present: the viewer offers internal edits. -/
  edit : Bool := true
  closed : Bool
  deriving ToJson, FromJson

@[tactic diagramInternalMarker]
def evalInternalMarker : Tactic := fun stx => do
  let tmpl : Ident := ⟨stx[3]⟩
  let steps : Array (TSyntax `diagramInternalStep) := stx[4].getArgs.map (⟨·⟩)
  let tgtE? ← (do
    let ty ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
    match_expr ty with
    | Diagram.Internal.Cell _ _ _ te => pure (some te)
    | _ => pure none : TacticM (Option Expr))
  let st ← Diagram.Tactic.Internal.runInternalBlock tmpl steps (requireFinish := false)
  let fm ← getFileMap
  let some marker := fm.lspRangeOfStx? stx[0] | return
  let some lastRange := fm.lspRangeOfStx? stx[4] | return
  let some firstStep := stx[4].getArgs[0]? | return
  let some firstRange := fm.lspRangeOfStx? firstStep | return
  let closeText? ← match tgtE? with
    | some te => do
      let s := ((← ppExpr te).pretty 100000).trimAscii.toString
      pure (if s.length ≤ 160 && !s.contains '\n' then some s else none)
    | none => pure none
  let some cur := st.cur | return
  let gens := gensOf st.P
  let data : ViewData := { title := s!"current cell ({tmpl.getId})", sig := st.P.sig, gens,
                           diag := ⟨st.n + 1, cur⟩, cones := st.P.cones }
  let some stop := stx[4].getTailPos? | return
  let token ← storeView data
  storeEdit token { marker, insertAt := lastRange.end, indent := firstRange.start.character,
                    n := st.n, goalTgt := st.t, closeText?, closed := st.closed,
                    P? := some st.P, stamp := .ofText fm.source stop }
  let props : EditViewProps := { view := token, title := data.title, dim := st.n + 1, closed := st.closed }
  Widget.savePanelWidgetInfo DiagramView.javascriptHash (pure (toJson props)) stx[0]

/-! ## Moves at an occurrence -/

/-- A move offered at an occurrence. -/
structure ICandidate where
  /-- The step line, as it will be inserted. -/
  line : String
  kind : String
  gen? : Option String := none
  boundary? : Option String := none
  ok : Bool
  error? : Option String := none
  /-- The boundaries of the cell after the move. -/
  after? : Option String := none
  deriving ToJson, FromJson, Inhabited

/-- `source` / `target`. -/
def bdryName : Boundary → String
  | .source => "source"
  | .target => "target"

/-- Does the embedding `emb` of the pattern `p` (an `n`-diagram) cover the point `c` of the
boundary?  (Coordinates shift by `2 · offset` on every axis.) -/
def embCovers (sig : Signature) (n : Nat) (p : Diag n) (emb : List Nat) (c : List Nat) : Bool :=
  match points sig n p with
  | .ok pts => pts.any fun q =>
      let qc := q.coord.map Height.toNat
      qc.length == c.length && (qc.zip (emb.zip c)).all fun (a, e, x) => a + 2 * e == x
  | .error _ => false

/-- The moves at occurrence `occ` (a coordinate in the current cell `cur`). -/
def candidatesAt (v : ViewData) (ctx : InternalEditCtx) (occ : List Nat) : Array ICandidate := Id.run do
  let ⟨m, cur⟩ := v.diag
  let names (i : Nat) : String := (v.gens[i]?.map (·.name)).getD s!"#{i}"
  let dims (i : Nat) : Nat := (v.gens[i]?.map (·.dim)).getD 0
  let mut out : Array ICandidate := #[]
  match m, cur with
  | 0, _ => return #[]
  | n + 1, cur =>
    let top := 2 * cur.size
    -- the boundaries the picked point lies in (both, for an identity): target first
    let bs : List Boundary := match occ.head? with
      | some h => (if h == top then [.target] else []) ++ (if h == 0 then [.source] else [])
      | none => []
    for b in bs do
      let c := occ.drop 1
      for g in v.gens do
        let inv := v.sig.gens.any fun e => e.gen.id == g.id && e.invertible
        for form in Diagram.Internal.Moves.genForms inv do
          if g.dim + (if form == .bubble then 1 else 0) != n + 1 then continue
          let some cone := (v.cones[g.id]?).bind id | continue
          let .ok fd := Diagram.Internal.Moves.formDiag v.sig form cone | continue
          let some gd := asDim (n + 1) fd | continue
          let pat : Except CoreError (Diag n) := match b with
            | .target => .ok gd.src
            | .source => gd.tgt v.sig
          let .ok p := pat | continue
          let .ok embs := attachEmbeddings v.sig cur gd b | continue
          for h : k in [:embs.length] do
            let emb := embs[k]
            unless embCovers v.sig n p emb c do continue
            let line := s!"attach {form.text g.name} at {bdryName b}{if embs.length > 1 then s!" #{k + 1}" else ""}"
            let res := match attach v.sig cur gd b emb with
              | .ok d => match d.check v.sig with
                | .ok () =>
                  let t := match d.tgt v.sig with
                    | .ok e => describeN v.sig names dims n e
                    | .error _ => "?"
                  (true, none, some s!"{describeN v.sig names dims n d.src} ⇒ {t}")
                | .error e => (false, some s!"the attachment does not check: {repr e}", none)
              | .error e => (false, some s!"{repr e}", none)
            out := out.push { line, kind := "attach", gen? := some g.name, boundary? := some (bdryName b),
                              ok := res.1, error? := res.2.1, after? := res.2.2 }
    -- homotopy moves at a point of the target or source slice: the elaborator's own gated steps
    if let some P := ctx.P? then
      for b in bs do
        for (line, d) in Diagram.Internal.Moves.movesAt P cur (occ.drop 1) b do
          let t := match d.tgt v.sig with
            | .ok e => describeN v.sig names dims n e
            | .error _ => "?"
          out := out.push { line, kind := if line.startsWith "contract" then "contract" else "expand",
                            boundary? := some (bdryName b),
                            ok := true, after? := some s!"{describeN v.sig names dims n d.src} ⇒ {t}" }
    -- close: the target is the goal's target
    if let some ct := ctx.closeText? then
      if h : ctx.n = n then
        if cur.tgt v.sig = .ok (h ▸ ctx.goalTgt) then
          out := out.push { line := s!"finish {ct}", kind := "close", ok := true }
    return out

/-! ## RPC -/

structure ISuggestParams where
  protocol : Nat
  view : Nat
  occ : Array Nat
  deriving ToJson, FromJson

structure ISuggestResponse where
  docVersion : Nat
  candidates : Array ICandidate
  /-- Why there is nothing to offer at this occurrence. -/
  note? : Option String := none
  /-- Why the document cannot be edited, if it cannot (`readOnlyReason?`): the moves are shown,
  checked, with no way to insert them. -/
  readOnly? : Option String := none
  deriving ToJson, FromJson

structure IEditParams where
  protocol : Nat
  docVersion : Nat
  view : Nat
  occ : Array Nat
  index : Nat
  deriving ToJson, FromJson

/-- The view and edit context of a token, provided the document still holds the text the block
was elaborated from (`select/stale` otherwise: the InfoView shows the new view once the block is
elaborated again). -/
def editOf (token : Nat) : RequestM (ViewData × InternalEditCtx) := do
  let some v ← lookupView token
    | reject "select/stale" "this view is no longer stored on the server: re-elaborate the block"
  let some c ← lookupEdit token
    | reject "select/stale" "this view is not an internal editor (`diagram? internal`)"
  unless c.stamp.matches (← RequestM.readDoc).meta.text.source do
    reject "select/stale" "the text up to the end of the block changed since this view was \
      elaborated: wait for the new view; nothing was edited"
  return (v, c)

@[server_rpc_method]
def rpcInternalSuggest (p : Payload ISuggestParams) : RequestM (RequestTask ISuggestResponse) :=
  RequestM.asTask do
    let p ← p.get "rpcInternalSuggest"
    let doc ← RequestM.readDoc
    let readOnly? ← readOnlyReason? doc.meta.uri
    let (v, c) ← editOf p.view
    if c.closed then
      return { docVersion := doc.meta.version, candidates := #[], note? := some "the block is finished",
               readOnly? }
    if p.occ.size != v.diag.1 then
      reject "select/out-of-range" s!"an occurrence has {v.diag.1} coordinates"
    let cs := candidatesAt v c p.occ.toList
    let note? := if cs.isEmpty then
        some "attach at a point of the source (bottom) or target (top) slice of the current cell"
      else none
    return { docVersion := doc.meta.version, candidates := cs, note?, readOnly? }

/-- Plan the edit of a candidate: append its step to the block (and for `finish`, turn the
marker `diagram?` into `diagram`). -/
def planInternalEdit (uri : String) (version : Nat) (text : FileMap) (c : InternalEditCtx)
    (cand : ICandidate) : Except String Lsp.TextDocumentEdit := do
  let mtext ← rangeText text c.marker
  unless mtext == "diagram?" do throw "the marker range no longer holds `diagram?`"
  let eol := if text.source.contains '\r' then "\r\n" else "\n"
  let ins : Lsp.TextEdit :=
    { range := ⟨c.insertAt, c.insertAt⟩,
      newText := eol ++ String.ofList (List.replicate c.indent ' ') ++ cand.line }
  let edits := if cand.kind == "close" then #[{ range := c.marker, newText := "diagram" }, ins] else #[ins]
  return { textDocument := { uri, version? := some version }, edits }

@[server_rpc_method]
def rpcInternalEdit (p : Payload IEditParams) : RequestM (RequestTask Lsp.TextDocumentEdit) :=
  RequestM.asTask do
    let p ← p.get "rpcInternalEdit"
    let doc ← RequestM.readDoc
    if doc.meta.version != p.docVersion then
      reject "edit/stale-version" s!"stale document: the request was made for version \
        {p.docVersion}, the document is at version {doc.meta.version}; nothing was edited"
    checkWritable doc.meta.uri
    let (v, c) ← editOf p.view
    if c.closed then reject "unsupported/step" "the block is finished"
    if p.occ.size != v.diag.1 then
      reject "select/out-of-range" s!"an occurrence has {v.diag.1} coordinates"
    let cs := candidatesAt v c p.occ.toList
    let some cand := cs[p.index]?
      | reject "select/out-of-range" s!"no move number {p.index} at this occurrence"
    unless cand.ok do
      reject (classifyError cand.kind (cand.error?.getD "")).code
        s!"`{cand.line}` does not check: {cand.error?.getD ""}"
    checkNotEdited "the check of the move"
    match planInternalEdit doc.meta.uri doc.meta.version doc.meta.text c cand with
    | .ok e => return e
    | .error e => reject "edit/out-of-range" e

end Diagram.Widget
