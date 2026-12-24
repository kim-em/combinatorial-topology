module

public meta import Diagram.Widget.NScene
public import Diagram.Widget.NScene
public meta import Diagram.Widget.Panel
public import Diagram.Widget.Panel
public meta import Diagram.Tactic.Internal
public import Diagram.Tactic.Internal

/-!
# `#diagram_view`: the n-dimensional viewer of an internal diagram (M3)

`#diagram_view t` shows a saved internal diagram `t` — a `Cell P k s t`, an `IDiag P n`, or a
`Diag n` with `#diagram_view t using P` — in the InfoView, without changing it (PLAN §9.1:
"a command analogous to `#string_diagram` renders … a saved internal diagram").  It prints a
textual summary (dimension, boundaries, the heights and events of the outermost axis) and
attaches the panel widget `DiagramView`, whose props hold the token of the evaluated code in
a bounded server-side store (`ViewData`, `viewStore`); no code leaves the server.

The panel reads slices lazily through one RPC:

| method | request | result |
|---|---|---|
| `Diagram.Widget.rpcSlice` | `protocol`, the `view` token, `path` (interleaved heights, outermost first), `maxDim?` | `NScene` (schema `diagram.nscene` v1, `Diagram.Widget.NScene`) |

Every slice is computed by `Diagram.Widget.sliceAt`, i.e. by `Diag.slices`, so what the panel
shows is an actual slice of the Lean-side code.
-/

public meta section

namespace Diagram.Widget

open Lean Server Elab Meta Term Command
open Diagram.Core Diagram.Internal

/-- The server-side data of a view: the evaluated code and its presentation. -/
structure ViewData where
  title : String
  sig : Signature
  gens : Array NGen
  diag : Σ n, Diag n
  /-- The atomic cones of the presentation (for editing views). -/
  cones : List (Option (Σ n, Diag n)) := []

/-- The views of this server process, by token, oldest first (a bounded snapshot store, PLAN
§9.1: a token outlives at most `maxViews` later views; the command re-registers its view
whenever it is elaborated again). -/
initialize viewStore : IO.Ref (Array (Nat × ViewData)) ← IO.mkRef #[]

/-- The last token handed out.  Each file worker has its own store, so tokens start at a
clock-based offset: tokens of different files (one InfoView) never coincide. -/
initialize viewCounter : IO.Ref Nat ← do IO.mkRef ((← IO.monoNanosNow) % 1000000000000 * 1000)

/-- How many views the store keeps. -/
def maxViews : Nat := 256

/-- Register a view; returns its token. -/
def storeView (v : ViewData) : IO Nat := do
  let id ← viewCounter.modifyGet fun n => (n + 1, n + 1)
  viewStore.modify fun a =>
    let a := a.push (id, v)
    if a.size > maxViews then a.extract (a.size - maxViews) a.size else a
  return id

/-- The view of a token, if it is still stored. -/
def lookupView (id : Nat) : IO (Option ViewData) := do
  return ((← viewStore.get).find? (·.1 == id)).map (·.2)

/-- Props of the `DiagramView` panel: the token of the view. -/
structure ViewProps where
  view : Nat
  title : String
  dim : Nat
  deriving ToJson, FromJson

structure SliceParams where
  protocol : Nat
  view : Nat
  path : Array Nat
  /-- Largest dimension of a slice whose geometry is returned (default 3, at most 3). -/
  maxDim? : Option Nat := none
  deriving ToJson, FromJson

@[server_rpc_method]
def rpcSlice (p : Payload SliceParams) : RequestM (RequestTask NScene) := RequestM.asTask do
  let p ← p.get "rpcSlice"
  let maxDim := p.maxDim?.getD 3
  if maxDim > 3 then
    reject "unsupported/dimension" s!"maxDim {maxDim}: slices of dimension above 3 have no geometry"
  let some v ← lookupView p.view
    | reject "select/stale"
        "this view is no longer stored on the server: re-elaborate the `#diagram_view` command"
  if p.path.size > v.diag.1 then
    reject "select/out-of-range" s!"a path of length {p.path.size} in a {v.diag.1}-diagram"
  return nsceneAt v.sig v.title v.gens v.diag p.path.toList maxDim

/-- The viewer panel (same bundle as `DiagramPanel`, a distinct module and hash; the bundle
tells the panels apart by their props). -/
@[widget_module]
def DiagramView : Widget.Module where
  javascript := DiagramPanel.javascript ++ "\n// Diagram.Widget.DiagramView\n"

/-- The generators of a checked presentation. -/
def gensOf (P : CheckedPres) : Array NGen :=
  (P.pres.gens.toArray.zipIdx).map fun (g, i) => { id := i, name := g.name, dim := g.dim }

/-- A one-line summary of the outermost axis. -/
def axisSummary (sig : Signature) (gens : Array NGen) (d : Σ n, Diag n) : String :=
  let names (i : Nat) : String := (gens[i]?.map (·.name)).getD s!"#{i}"
  let dims (i : Nat) : Nat := (gens[i]?.map (·.dim)).getD 0
  let evs := eventsOf d
  let labels := eventLabelsOf sig names dims d evs
  let ev := ", ".intercalate ((evs.zip labels).map fun (h, l) => s!"S{h / 2} ({l})")
  s!"{heightsOf d} heights, {evs.length} event(s){if evs.isEmpty then "" else ": " ++ ev}"

/-- `#diagram_view t [using P]`: show an internal diagram in the n-dimensional viewer. -/
syntax (name := diagramView) "#diagram_view " term (" using " term)? : command

/-- The presentation, dimension and code of a view term. -/
def viewTarget (t : Expr) (P? : Option Expr) : MetaM (Expr × Expr × Expr) := do
  let ty ← whnfR (← instantiateMVars (← inferType t))
  match_expr ty with
  | Diagram.Internal.Cell P k _ _ => return (P, k, ← mkAppM ``Cell.code #[t])
  | Diagram.Internal.IDiag P n => return (P, n, ← mkAppM ``IDiag.code #[t])
  | Diagram.Core.Diag n =>
    let some P := P? | throwError "#diagram_view: a `Diag {n}` needs a presentation: \
      `#diagram_view t using P`"
    return (P, n, t)
  | _ => throwError "#diagram_view: expected a `Cell P k s t`, an `IDiag P n` or a `Diag n`, \
      got{indentExpr ty}"

elab_rules : command
  | `(command| #diagram_view%$tk $t:term $[using $P?]?) => liftTermElabM do
    let te ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let te ← instantiateMVars te
    let Pe? ← P?.mapM fun P => do
      let e ← elabTerm P (some (mkConst ``CheckedPres))
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let (Pe, ne, code) ← viewTarget te Pe?
    let Pe ← instantiateMVars Pe
    if te.hasFVar || te.hasMVar || Pe.hasMVar then
      throwError "#diagram_view: the diagram must be a closed term"
    let P ← Diagram.Tactic.Internal.evalCheckedPres Pe
    let n ← unsafe evalExpr Nat (mkConst ``Nat) ne
    let d ← Diagram.Tactic.Internal.evalDiag n code
    -- the term as written (a long pretty-printed code would be unreadable)
    let pp := (← ppExpr te).pretty 100000
    let title : String := match t.raw.getSubstring? (withLeading := false) (withTrailing := false) with
      | some ss => ss.toString
      | none => pp
    let gens := gensOf P
    let sig := P.sig
    let dd : Σ n, Diag n := ⟨n, d⟩
    match d.check sig with
    | .error _ => throwError "#diagram_view: `{title}` is not a well-formed {n}-diagram over \
        {Pe}"
    | .ok () => pure ()
    let names (i : Nat) : String := (gens[i]?.map (·.name)).getD s!"#{i}"
    let dims (i : Nat) : Nat := (gens[i]?.map (·.dim)).getD 0
    let bdry : String := match n, d with
      | 0, _ => "a point"
      | k + 1, d =>
        let s := describeN sig names dims k d.src
        let t := match d.tgt sig with
          | .ok e => describeN sig names dims k e
          | .error _ => "?"
        s!"{s} ⇒ {t}"
    logInfoAt tk m!"{title} : {bdry}, a {n}-diagram over {Pe}; outermost axis: \
      {axisSummary sig gens dd}"
    let data : ViewData := { title, sig, gens, diag := dd }
    let token ← storeView data
    let props : ViewProps := { view := token, title, dim := n }
    Widget.savePanelWidgetInfo DiagramView.javascriptHash (pure (toJson props)) tk

end Diagram.Widget
