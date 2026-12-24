/*
 * Diagram editor and proof reader panels.
 *
 * Loaded by the Lean InfoView as the widget modules `Diagram.Widget.DiagramPanel` (the editor,
 * shown by a `diagram?` marker, whose props carry the marker range) and
 * `Diagram.Widget.DiagramReader` (the read-only proof reader, opt-in with `show_panel_widgets`),
 * and `Diagram.Widget.DiagramView` (the n-dimensional viewer of `#diagram_view`, `./viewer`,
 * whose props carry a server-side `view` reference).
 * `react`, `react/jsx-runtime` and `@leanprover/infoview` are *external*: the InfoView supplies
 * its own copies through its import map, so there is exactly one React in the page (a bundled
 * second copy would break hooks).
 *
 * The panels never send code to the server: the editor sends typed `EditAction`s and
 * `Selection`s, and the server answers with checked tactic lines and versioned
 * `TextDocumentEdit`s.
 */
import * as React from 'react'
import { EditorContext, useRpcSession, useEvent } from '@leanprover/infoview'
import type { PanelWidgetProps } from '@leanprover/infoview'
import {
  PROTOCOL_VERSION, Scene, GoalScene, Side, SubDiagram, Layer, Selection, ClickMode,
  validateScene, validateGoals, layoutSide, sliceSub, segmentPath, isTurn, wireColour, clickLayer,
  clickStrand, layersInRect, describeSelection, nodeLabel, rangeOf, SideLayout, strandsNear, fitLabel,
} from './scene'
import { DiagramViewer } from './viewer'
import { useInflight } from './inflight'

interface LspPosition { line: number; character: number }
interface LspRange { start: LspPosition; end: LspPosition }
interface TextDocumentEdit {
  textDocument: { uri: string; version: number | null }
  edits: { range: LspRange; newText: string }[]
}
interface EditAction {
  kind: string; side: string; i: number; j: number; rule: number; symm: boolean
  layers?: number[]; scalar?: number; wire?: number; occ?: number; including?: string
}
interface CheckResult { tactic: string; ok: boolean; error?: string; after: GoalScene[] }
/** `block`: the same step in the conventional block grammar, if it has one. */
interface Candidate { action: EditAction; result: CheckResult; block?: string }
/** A move that does not check: the line that was tried (`block`: as a block step, for display
 * only) and why, with its `docs/Syntax.md` error code.  It is shown greyed out, never inserted. */
interface Rejected { action: EditAction; tactic: string; block?: string; code: string; message: string }
interface PlannedEdit {
  protocol: number; tactic: string; edit: TextDocumentEdit; newSelection: LspRange
  insertedRange: LspRange; insertedText: string
}
interface ProofStep {
  text: string; range: LspRange; kind: string; current: boolean
  before: GoalScene[]; after: GoalScene[]; goalsBefore: number; goalsAfter: number
  relation?: GoalScene; structuralOnly: boolean; error?: string
}
interface ProofView {
  schema: string; version: number; snapshot: string
  sections: { kind: string; range: LspRange; steps: ProofStep[] }[]; error?: string
  /** Why the document cannot be edited, if it cannot: no "apply to this file". */
  readOnly?: string
}

interface Replacement {
  schema: string; version: number; ok: boolean; script: string[]
  steps: { original: string; lines: string[] }[]
  range: LspRange; newText: string; edit?: TextDocumentEdit; error?: string
}

/** `block`: the marker is a step of a `diagram conventional` block, so steps are inserted as block steps. */
type Props = PanelWidgetProps & { marker?: LspRange; block?: boolean }

const NS = 'Diagram.Widget.'
const FG = 'var(--vscode-editor-foreground, #333)'
const BG = 'var(--vscode-editor-background, #fff)'

function errMsg(e: any): string {
  if (e && typeof e === 'object' && 'message' in e) return String(e.message)
  return String(e)
}

/** The code of a coded refusal `diagram [code]: message`. */
export function refusalCode(m: string): string | undefined {
  return /(?:diagram|action) \[([A-Za-z0-9/-]+)\]/.exec(m)?.[1]
}

/** A refusal of a view that no longer matches the document: the panel requests a new view. */
export function isStale(m: string): boolean {
  const c = refusalCode(m)
  return c === 'select/stale' || c === 'edit/stale-version'
}

/** A refusal after which the panel requests a new view: a stale view, or an answer the server
dropped because the document changed while it was computed (`limit/cancelled`). */
export function needsNewView(m: string): boolean {
  return isStale(m) || refusalCode(m) === 'limit/cancelled'
}

/** The notice of a read-only document, shown before any click. */
function ReadOnlyNote({ reason, what }: { reason: string; what: string }) {
  return <div className="diagram-read-only" data-testid="read-only" role="status"
      style={{ margin: '4px 0', padding: '2px 6px', borderLeft: '3px solid var(--vscode-editorWarning-foreground, #b58900)' }}>
    Edits are unavailable: {reason}. {what}
  </div>
}

/** View settings shared by all diagrams of a panel. */
interface ViewSettings { structural: boolean; zoom: number }

/** Interaction callbacks of one rendered diagram (absent: read-only). */
interface DiagramHandlers {
  /** canonical layer `k` clicked (in the diagram of scalar `scalar`, if given) */
  onLayer?: (k: number, mode: ClickMode) => void
  onStrand?: (boundary: number, pos: number) => void
  /** a structural layer of a literal view clicked: the cut of the canonical diagram it sits in */
  onCut?: (boundary: number, pos: number) => void
  onRegion?: (layers: number[], add: boolean) => void
  onInfo?: (msg: string) => void
}

const modeOf = (e: React.MouseEvent | React.KeyboardEvent): ClickMode =>
  e.shiftKey ? 'range' : (e.ctrlKey || e.metaKey) ? 'toggle' : 'replace'

/** One diagram as SVG.  `canonOf` maps a layer of the drawn view to its canonical index. */
function DiagramSvg({ d, name, zoom, highlight, strandSel, canonOf, h, scalarOf, testSide }: {
  d: SubDiagram; name: string; zoom: number
  highlight: (k: number) => boolean
  strandSel?: { boundary: number; wire: number }
  canonOf: (l: Layer) => number | undefined
  h: DiagramHandlers
  /** marks scalar layers with an inner diagram */
  scalarOf?: (l: Layer) => boolean
  /** `data-side` of the svg (only for the main view of a side) */
  testSide?: string
}) {
  const L: SideLayout = layoutSide(d)
  const wireById = new Map(d.wires.map(w => [w.id, w]))
  const [drag, setDrag] = React.useState<{ x0: number; y0: number; x1: number; y1: number } | undefined>()
  const svgRef = React.useRef<SVGSVGElement>(null)
  const toSvg = (e: React.MouseEvent) => {
    const r = svgRef.current!.getBoundingClientRect()
    return { x: (e.clientX - r.left) / zoom, y: (e.clientY - r.top) / zoom }
  }
  // the strand picker: a click selects the nearest strand; strands that overlap there (crossings,
  // strands meeting at a node) are offered in turn by repeated clicks at the same spot
  const pickRef = React.useRef<{ x: number; y: number; keys: string; idx: number } | undefined>()
  const [pick, setPick] = React.useState<string | undefined>()
  const pickAt = (e: React.MouseEvent): boolean => {
    if (!h.onStrand) return false
    const p = toSvg(e)
    // 8 screen pixels: when zoomed out, more strands are "under the pointer"
    const cs = strandsNear(L, p, 8 / zoom)
    if (cs.length === 0) return false
    const keys = cs.map(c => `${c.k}.${c.pos}`).join(' ')
    const last = pickRef.current
    const again = last && last.keys === keys && Math.hypot(last.x - p.x, last.y - p.y) < 4
    const idx = again && cs.length > 1 ? (last!.idx + 1) % cs.length : 0
    pickRef.current = { x: p.x, y: p.y, keys, idx }
    const c = cs[idx]
    const label = wireById.get(c.wire)?.label ?? ''
    if (cs.length > 1) {
      const msg = `strand ${label} (${idx + 1} of ${cs.length} here; click again for the next)`
      setPick(`${idx + 1}/${cs.length}`)
      h.onInfo?.(msg)
    } else setPick(undefined)
    h.onStrand(c.k, c.pos)
    return true
  }
  const segs = [...L.segments].sort((a, b) => (a.over ? 1 : 0) - (b.over ? 1 : 0))
  return (
    <svg ref={svgRef} width={L.width * zoom} height={L.height * zoom} viewBox={`0 0 ${L.width} ${L.height}`}
        role="img" aria-label={`${name} string diagram`} data-side={testSide} data-view={name}
        data-pick={pick}
        style={{ display: 'block', flex: 'none', userSelect: 'none' }}>
      {/* background: drag to select a region */}
      <rect x={0} y={0} width={L.width} height={L.height} fill="transparent" className="diagram-bg"
        onPointerDown={e => {
          if (!h.onRegion || e.button !== 0 || e.altKey) return
          const p = toSvg(e); setDrag({ x0: p.x, y0: p.y, x1: p.x, y1: p.y })
          ;(e.target as Element).setPointerCapture?.(e.pointerId)
        }}
        onPointerMove={e => { if (drag) { const p = toSvg(e); setDrag({ ...drag, x1: p.x, y1: p.y }) } }}
        onPointerUp={e => {
          if (!drag) return
          setDrag(undefined)
          if (Math.abs(drag.x1 - drag.x0) + Math.abs(drag.y1 - drag.y0) < 6) { pickAt(e); return }
          h.onRegion?.(layersInRect(L, drag, canonOf), e.ctrlKey || e.metaKey || e.shiftKey)
        }} />
      {segs.map((s, k) => {
        const w = wireById.get(s.wire)
        const sort = w?.sort ?? 'C'
        const path = segmentPath(s)
        const width = sort === 'D' ? 5 : sort === 'U' ? 1.5 : 2.2
        return <g key={`s${k}`}>
          {s.over && <path d={path} fill="none" stroke={BG} strokeWidth={width + 5} />}
          {strandSel && s.fromB && s.fromB.k === strandSel.boundary && s.fromB.pos === strandSel.wire &&
            <path d={path} fill="none" stroke="#d62728" strokeOpacity={0.35} strokeWidth={width + 5}
              className="diagram-strand-picked" pointerEvents="none" />}
          <path d={path} fill="none" stroke={wireColour(w?.label ?? '', sort)}
            strokeWidth={width} strokeDasharray={sort === 'U' ? '3 3' : undefined}
            data-wire={s.wire} className="diagram-strand"
            style={{ cursor: h.onStrand && (s.fromB || s.toB) ? 'pointer' : undefined }}
            onClick={e => { if (pickAt(e)) e.stopPropagation() }}>
            <title>{w?.label}</title>
          </path>
        </g>
      })}
      {L.sourceLabels.map(l => <text key={`src${l.wire}`} x={l.x + 4} y={l.y + 9} fontSize={11}
        fill={FG} className="diagram-wire-label"><title>{wireById.get(l.wire)?.label}</title>{fitLabel(wireById.get(l.wire)?.label ?? '', 16)}</text>)}
      {L.targetLabels.map(l => <text key={`tgt${l.wire}`} x={l.x + 4} y={l.y} fontSize={11}
        fill={FG} className="diagram-wire-label"><title>{wireById.get(l.wire)?.label}</title>{fitLabel(wireById.get(l.wire)?.label ?? '', 16)}</text>)}
      {L.regionLabels.map(r => <text key={`r${r.k}.${r.pos}`} className="diagram-region"
        data-boundary={r.k} data-pos={r.pos} x={r.x} y={r.y + 4} textAnchor="middle" fontSize={10}
        fontStyle="italic" fill="#999" pointerEvents="none">{r.label}</text>)}
      {h.onStrand && L.points.map(p => {
        const on = strandSel && strandSel.boundary === p.k && strandSel.wire === p.pos
        return <circle key={`p${p.k}.${p.pos}`} cx={p.x} cy={p.y} r={on ? 5 : 4}
          className="diagram-point" data-boundary={p.k} data-pos={p.pos}
          fill={on ? '#d62728' : 'transparent'} stroke={on ? '#d62728' : 'none'}
          style={{ cursor: 'pointer' }}
          onClick={e => { e.stopPropagation(); pickAt(e) }}>
          <title>{`strand ${wireById.get(p.wire)?.label} (position ${p.pos} below layer ${p.k})`}</title>
        </circle>
      })}
      {L.nodes.map(n => {
        const l = n.layer
        const c = canonOf(l)
        const atCut = c === undefined && l.cut !== undefined && !!strandSel &&
          strandSel.boundary === l.cut && strandSel.wire === (l.cutWire ?? 0)
        const selected = (c !== undefined && highlight(c)) || atCut
        const isBraid = l.braid !== undefined
        const turn = isTurn(l)
        const fill = l.kind === 'scalar' ? '#fde9c8' : l.kind === 'structural' ? '#ddd' : '#e8f0fb'
        const label = nodeLabel(l)
        const click = (mode: ClickMode) => {
          if (c !== undefined) h.onLayer?.(c, mode)
          else if (l.cut !== undefined && h.onCut) h.onCut(l.cut, l.cutWire ?? 0)
          else h.onInfo?.(l.kind === 'structural'
            ? `${l.term} is structural (coherence): it is not a layer of the canonical diagram`
            : `layer ${l.index} has no canonical number here; select it in the canonical view`)
        }
        return (
          <g key={`n${l.index}`} className="diagram-node" data-layer={c ?? ''} data-view-layer={l.index}
              data-kind={l.kind} data-cut={l.cut ?? ''} data-glyph={l.glyph ?? ''} tabIndex={h.onLayer ? 0 : undefined} role={h.onLayer ? 'button' : undefined}
              aria-pressed={selected ? 'true' : 'false'}
              aria-label={`layer ${c ?? '-'}: ${l.term}`}
              style={{ cursor: h.onLayer ? 'pointer' : undefined }}
              onClick={e => { e.stopPropagation(); click(modeOf(e)) }}
              onKeyDown={e => { if (e.key === 'Enter' || e.key === ' ') click(modeOf(e)) }}>
            <title>{`${c ?? '·'}: ${l.term}`}</title>
            {isBraid || turn ?
              <circle cx={n.x} cy={n.y} r={8} fill={selected ? 'rgba(214,39,40,0.15)' : 'transparent'}
                stroke={selected ? '#d62728' : 'none'} strokeWidth={2} /> :
              <rect x={n.x - n.w / 2} y={n.y - n.h / 2} width={n.w} height={n.h} rx={5}
                fill={fill} stroke={selected ? '#d62728' : '#555'} strokeWidth={selected ? 2.5 : 1}
                strokeDasharray={scalarOf?.(l) ? '4 2' : undefined} />}
            {!isBraid && !turn && l.kind !== 'structural' &&
              <text x={n.x} y={n.y + 4} textAnchor="middle" fontSize={12} fill="#111" className="diagram-node-label">{label}</text>}
            {(isBraid || turn || l.kind === 'structural') &&
              <text x={n.x + n.w / 2 + 3} y={n.y + 4} fontSize={10} fill="#666">{label}</text>}
          </g>)
      })}
      {drag && <rect x={Math.min(drag.x0, drag.x1)} y={Math.min(drag.y0, drag.y1)}
        width={Math.abs(drag.x1 - drag.x0)} height={Math.abs(drag.y1 - drag.y0)}
        fill="rgba(31,119,180,0.1)" stroke="#1f77b4" strokeDasharray="4 2" pointerEvents="none" />}
    </svg>)
}

/** One side: its main (canonical or structural) view, and the insides of its scalars. */
function SideView({ side, goal, sel, view, slice, onSelect, onInfo, readOnly }: {
  side: Side; goal: number; sel?: Selection; view: ViewSettings
  slice?: [number, number]
  onSelect?: (f: (s: Selection | undefined) => Selection | undefined) => void
  onInfo?: (msg: string) => void
  readOnly?: boolean
}) {
  const [collapsed, setCollapsed] = React.useState<Set<number>>(new Set())
  if (side.error)
    return <div className="diagram-side-error" data-side={side.name}>{side.name}: {side.error}</div>
  const structural = view.structural && side.structural && side.structural.layers !== undefined
  let d: SubDiagram = structural ? side.structural! : side
  if (slice && !structural) d = sliceSub(d, slice[0], slice[1])
  const onSide = sel && sel.goal === goal && sel.side === side.name
  const main = onSide && sel!.scalar === undefined && sel!.boundary === undefined
  const canonOf = (l: Layer) => structural ? l.canon : l.index
  const h: DiagramHandlers = readOnly || !onSelect ? {} : {
    onLayer: (k, mode) => onSelect(s => clickLayer(s, goal, side.name, k, mode)),
    onStrand: structural ? undefined : (b, pos) => onSelect(s => clickStrand(s, goal, side.name, b, pos)),
    onCut: structural ? (b, pos) => onSelect(s => clickStrand(s, goal, side.name, b, pos)) : undefined,
    onRegion: (ls, add) => onSelect(s => {
      const base = add && s && s.goal === goal && s.side === side.name && s.scalar === undefined ? s.layers : []
      const layers = [...new Set([...base, ...ls])].sort((a, b) => a - b)
      return layers.length ? { goal, side: side.name, layers } : s
    }),
    onInfo,
  }
  const scalars = side.scalars ?? []
  const shown = scalars.filter(sc => sc.diagram.layers.length >= 2 && !collapsed.has(sc.layer))
  return (
    <div className="diagram-side" data-side-box={side.name} style={{ flex: 'none' }}>
      {(structural && side.structural?.error) &&
        <div style={{ fontSize: 11, opacity: 0.8 }}>{side.structural.error}</div>}
      <DiagramSvg d={d} name={structural ? `${side.name}-structural` : side.name} zoom={view.zoom}
        testSide={structural ? `${side.name}-structural` : side.name}
        highlight={k => !!main && sel!.layers.includes(k)}
        strandSel={onSide && sel!.boundary !== undefined ? { boundary: sel!.boundary, wire: sel!.wire! } : undefined}
        canonOf={canonOf} h={h}
        scalarOf={l => l.kind === 'scalar' && scalars.some(sc => sc.layer === l.index && sc.diagram.layers.length >= 2)} />
      {shown.map(sc => {
        const inner = view.structural && sc.structural && !sc.structural.error ? sc.structural : sc.diagram
        const innerStructural = inner !== sc.diagram
        const onThis = onSide && sel!.scalar === sc.layer
        return (
          <div key={sc.layer} className="diagram-scalar" data-side={side.name} data-scalar={sc.layer}
              style={{ border: '1px dashed #d9a441', borderRadius: 6, marginTop: 4, padding: 2, background: 'rgba(253,233,200,0.25)' }}>
            <div style={{ fontSize: 11 }}>
              inside scalar layer {sc.layer}{' '}
              <a className="pointer" onClick={() => setCollapsed(new Set([...collapsed, sc.layer]))}>(hide)</a>
            </div>
            <DiagramSvg d={inner} name={`${side.name}-scalar-${sc.layer}`} zoom={view.zoom * 0.85}
              highlight={k => !!onThis && sel!.layers.includes(k)}
              canonOf={l => innerStructural ? l.canon : l.index}
              h={readOnly || !onSelect ? {} : {
                onLayer: (k, mode) => onSelect(s => clickLayer(s, goal, side.name, k, mode === 'toggle' ? 'replace' : mode, sc.layer)),
                onInfo,
              }} />
          </div>)
      })}
      {scalars.filter(sc => collapsed.has(sc.layer)).map(sc =>
        <div key={`c${sc.layer}`} style={{ fontSize: 11 }}>
          <a className="pointer" onClick={() => { const c = new Set(collapsed); c.delete(sc.layer); setCollapsed(c) }}>
            show inside scalar layer {sc.layer}</a></div>)}
    </div>)
}

/** One goal pane: the goal text and its two sides. */
function GoalView({ g, sel, view, slice, onSelect, onInfo, readOnly, compact }: {
  g: GoalScene; sel?: Selection; view: ViewSettings; slice?: { goal: number; side: string; i: number; j: number }
  onSelect?: (f: (s: Selection | undefined) => Selection | undefined) => void
  onInfo?: (msg: string) => void
  readOnly?: boolean; compact?: boolean
}) {
  return (
    <div className="diagram-goal" data-goal={g.index} data-fingerprint={g.fingerprint}>
      <div className="font-code" style={{ whiteSpace: 'pre-wrap', marginBottom: 4, fontSize: compact ? 11 : undefined }}>{g.goal}</div>
      {g.error ? <div className="diagram-goal-error">{g.error}</div> :
        <div style={{ display: 'flex', alignItems: 'center', gap: 8 }}>
          {g.sides.map((s, k) => <React.Fragment key={s.name}>
            {k > 0 && <span style={{ fontSize: 18 }}>=</span>}
            <SideView side={s} goal={g.index} sel={sel} view={view} readOnly={readOnly}
              slice={slice && slice.goal === g.index && slice.side === s.name ? [slice.i, slice.j] : undefined}
              onSelect={onSelect} onInfo={onInfo} />
          </React.Fragment>)}
        </div>}
      {!compact && <details>
        <summary className="pointer">Layers (text)</summary>
        {g.sides.map(s => <ol key={s.name} className="diagram-layer-list" data-side={s.name}>
          {s.name}{s.layers.map(l => <li key={l.index}>{l.term}</li>)}</ol>)}
      </details>}
    </div>)
}

/** Zoom and structure controls. */
function ViewControls({ view, setView, extra }: {
  view: ViewSettings; setView: (v: ViewSettings) => void; extra?: React.ReactNode
}) {
  const z = (f: number) => setView({ ...view, zoom: Math.min(3, Math.max(0.4, +(view.zoom * f).toFixed(2))) })
  return (
    <div className="diagram-controls" style={{ display: 'flex', gap: 6, alignItems: 'center', flexWrap: 'wrap', margin: '4px 0' }}>
      <label title="show associators, unitors, ⊗≫ coherences and unit wires 𝟙_ as written">
        <input type="checkbox" data-testid="structural" checked={view.structural}
          onChange={e => setView({ ...view, structural: e.target.checked })} /> structure
      </label>
      <button data-testid="zoom-out" onClick={() => z(1 / 1.25)} title="zoom out">−</button>
      <span data-testid="zoom">{Math.round(view.zoom * 100)}%</span>
      <button data-testid="zoom-in" onClick={() => z(1.25)} title="zoom in">+</button>
      <button data-testid="zoom-reset" onClick={() => setView({ ...view, zoom: 1 })} title="reset zoom">1:1</button>
      {extra}
    </div>)
}

/** A scrollable, resizable pane: scroll or Alt-drag (or middle-drag) to pan, Ctrl+wheel to zoom. */
function Pane({ children, view, setView, testid }: {
  children: React.ReactNode; view: ViewSettings; setView: (v: ViewSettings) => void; testid?: string
}) {
  const ref = React.useRef<HTMLDivElement>(null)
  const pan = React.useRef<{ x: number; y: number; l: number; t: number } | undefined>()
  return (
    <div ref={ref} className="diagram-pane" data-testid={testid}
      style={{ overflow: 'auto', resize: 'both', maxHeight: 560, minWidth: 160, border: '1px solid rgba(128,128,128,0.35)', borderRadius: 4, padding: 4 }}
      onWheel={e => {
        if (!e.ctrlKey) return
        e.preventDefault()
        const f = e.deltaY < 0 ? 1.1 : 1 / 1.1
        setView({ ...view, zoom: Math.min(3, Math.max(0.4, +(view.zoom * f).toFixed(2))) })
      }}
      onPointerDown={e => {
        if (!(e.button === 1 || e.altKey) || !ref.current) return
        pan.current = { x: e.clientX, y: e.clientY, l: ref.current.scrollLeft, t: ref.current.scrollTop }
        e.preventDefault()
      }}
      onPointerMove={e => {
        if (!pan.current || !ref.current) return
        ref.current.scrollLeft = pan.current.l - (e.clientX - pan.current.x)
        ref.current.scrollTop = pan.current.t - (e.clientY - pan.current.y)
      }}
      onPointerUp={() => { pan.current = undefined }}
      onPointerLeave={() => { pan.current = undefined }}>
      {children}
    </div>)
}

function DiagramEditor(props: Props & { marker: LspRange }) {
  const rs = useRpcSession()
  const ec = React.useContext(EditorContext)
  const [scene, setScene] = React.useState<Scene | undefined>()
  const [error, setError] = React.useState<string | undefined>()
  const [sel, setSel] = React.useState<Selection | undefined>()
  const [cands, setCands] = React.useState<Candidate[] | undefined>()
  const [rejected, setRejected] = React.useState<Rejected[]>([])
  const [status, setStatus] = React.useState<string>('')
  const [lastEdit, setLastEdit] = React.useState<PlannedEdit | undefined>()
  // a refused move that needs structure the goal does not have (`rule/unlicensed`)
  const [unlicensed, setUnlicensed] = React.useState<string | undefined>()
  const [busy, setBusy] = React.useState(false)
  const [view, setView] = React.useState<ViewSettings>({ structural: false, zoom: 1 })
  const [focus, setFocus] = React.useState<number | undefined>()
  const [slice, setSlice] = React.useState<{ goal: number; side: string; i: number; j: number } | undefined>()
  // bumped when the server refuses the view as stale: the scene is requested again
  const [reload, setReload] = React.useState(0)
  // requests in flight (`./inflight`): a new selection, another Insert, a move of the cursor or an
  // edit of the document cancels them at once, with feedback; their late answers are dropped
  const uri = props.pos.uri
  // what the last user action (or a move of the cursor, or an edit) cancelled: its own line, so
  // that the status line keeps the result of the request that superseded it
  const [cancelNote, setCancelNote] = React.useState<string | undefined>()
  const { inf, cancel, counts } = useInflight(uri, (msg, ts) => {
    setCancelNote(msg)
    if (ts.some(t => t.kind === 'edit')) { setBusy(false); setStatus('') }
  })
  /** Where the editor's cursor is now (the panel's `pos` follows it only after a render). */
  const cursorNow = () => {
    const c = ec.events.changedCursorLocation.current
    return c ? { uri: c.uri, ...c.range.start } : { uri, line: props.pos.line, character: props.pos.character }
  }
  useEvent(ec.events.changedCursorLocation, loc => {
    if (inf.size === 0) return
    // the cursor moved away from where each edit request was made (not a re-sent location)
    cancel('the cursor moved', t => t.kind === 'edit' && (!loc || !t.at || loc.uri !== t.at.uri ||
      loc.range.start.line !== t.at.line || loc.range.start.character !== t.at.character))
  }, [inf, cancel])
  const readOnly = scene?.readOnly

  // (Re)load the scene whenever the goals or the marker change, or the view went stale.  The
  // InfoView may re-render the panel with equal goals (after a move of the cursor, or while the
  // file is elaborated); the selection survives as long as its goal's fingerprint is unchanged,
  // and an answer equal to the shown scene but for its token keeps the shown scene, so its
  // candidates are not checked again (the shown token is for the same document version, and
  // stays valid; if it was dropped, the refusal asks for a new view, which replaces it).
  const sceneRef = React.useRef<Scene | undefined>()
  const sceneKey = React.useRef<string | undefined>()
  const sceneReload = React.useRef(reload)
  React.useEffect(() => {
    let cancelled = false
    rs.call<any, Scene>(NS + 'rpcScene', {
      protocol: PROTOCOL_VERSION, goals: props.goals, marker: props.marker, ...(props.block ? { block: true } : {}),
    })
      .then(s => {
        if (cancelled) return
        const bad = validateScene(s)
        const old = sceneRef.current
        const same = (g: number) => !bad && old !== undefined &&
          old.goals[g]?.fingerprint === s.goals[g]?.fingerprint
        const key = bad ? undefined : JSON.stringify([{ ...s, snapshot: '' }, props.marker, !!props.block])
        if (key !== undefined && key === sceneKey.current && sceneReload.current === reload && old) return
        sceneKey.current = key; sceneReload.current = reload
        setSel(cur => cur && same(cur.goal) ? cur : undefined)
        setSlice(cur => cur && same(cur.goal) ? cur : undefined)
        if (bad) { setError(bad); setScene(undefined); sceneRef.current = undefined }
        else { setError(s.error); setScene(s); sceneRef.current = s }
      })
      .catch(e => {
        if (cancelled) return
        const m = errMsg(e)
        // goals of an older elaboration: the InfoView sends the new ones when they are ready
        setError(isStale(m) ? `${m} (waiting for the new goals; nothing was edited)` : m)
        setScene(undefined); sceneRef.current = undefined; sceneKey.current = undefined
      })
    return () => { cancelled = true }
  }, [rs, props.goals, props.marker, reload])

  /** A refusal of the view: say so, and if the view is stale request a new one. */
  const refused = (prefix: string, m: string) => {
    if (needsNewView(m)) {
      setStatus(`${prefix}: ${m} (the view is being refreshed; nothing was edited)`)
      setReload(n => n + 1)
    } else setStatus(`${prefix}: ${m}`)
  }

  // Ask for checked candidates whenever the selection changes.
  React.useEffect(() => {
    setUnlicensed(undefined)
    if (!sel || !scene) { setCands(undefined); setRejected([]); return }
    let cancelled = false
    const g = scene.goals[sel.goal]
    setCands(undefined)
    setRejected([])
    if (!g) { setSel(undefined); return }
    const t = inf.begin('moves', `the check of moves for: ${describeSelection(sel)}`)
    rs.call<any, { candidates: Candidate[]; rejected?: Rejected[]; error?: string }>(NS + 'rpcSuggest', {
      protocol: PROTOCOL_VERSION, snapshot: scene.snapshot, goalIndex: sel.goal,
      selection: { side: sel.side, layers: sel.layers, scalar: sel.scalar, boundary: sel.boundary, wire: sel.wire },
    }).then(r => {
      if (!inf.settle(t) || cancelled) return
      setCands(r.candidates)
      setRejected(r.rejected ?? [])
      if (r.error) setStatus(r.error)
    }).catch(e => { if (inf.settle(t) && !cancelled) refused('no moves', errMsg(e)) })
    // a new scene (no user action) supersedes the check silently
    return () => { cancelled = true; inf.cancel('a new view', x => x === t) }
  }, [sel, scene])

  /** Run one edit request: a click supersedes the edit still in flight (with feedback), and the
   * planned edit is applied only if nothing cancelled it meanwhile.  Once handed to the editor the
   * edit is committed (its own `didChange` cancels nothing). */
  const runEdit = async <T,>(what: string, call: () => Promise<T>, commit: (r: T) => Promise<void>,
      onRefused: (m: string) => void) => {
    if (!cancel('another click', t => t.kind === 'edit')) setCancelNote(undefined)
    const t = inf.begin('edit', what, cursorNow())
    setBusy(true)
    setStatus(`${what}… (a click elsewhere, a move of the cursor or an edit cancels it)`)
    let r: T
    try { r = await call() } catch (e) {
      if (!inf.settle(t)) return
      setBusy(false)
      onRefused(errMsg(e))
      return
    }
    if (!inf.settle(t)) return
    try { await commit(r) } catch (e) { onRefused(errMsg(e)) } finally { setBusy(false) }
  }

  // inside a block the server inserts the block step (the view's `block`)
  const apply = (a: EditAction, goalIndex: number, line: string) => {
    if (!scene || readOnly) return
    const snapshot = scene.snapshot, docVersion = scene.docVersion
    return runEdit(`the insertion of \`${line}\``,
      () => rs.call<any, PlannedEdit>(NS + 'rpcPrepareEdit', {
        protocol: PROTOCOL_VERSION, snapshot, docVersion, goalIndex, action: a,
      }),
      async pe => {
        await ec.api.applyEdit({ documentChanges: [pe.edit] })
        setLastEdit(pe)
        setStatus(`inserted: ${pe.tactic}`)
        await ec.revealLocation({ uri: pe.edit.textDocument.uri, range: pe.newSelection })
      },
      m => {
        refused('refused', m)
        // the server refused before planning any edit, so the source is unchanged
        const k = m.indexOf('diagram [rule/unlicensed]')
        if (k >= 0) setUnlicensed(m.slice(k))
      })
  }

  const undo = () => {
    if (!lastEdit || readOnly) return
    const le = lastEdit
    return runEdit(`the undo of \`${le.tactic}\``,
      () => rs.call<any, TextDocumentEdit>(NS + 'rpcPrepareUndo', {
        protocol: PROTOCOL_VERSION, insertedRange: le.insertedRange, insertedText: le.insertedText,
      }),
      async te => {
        await ec.api.applyEdit({ documentChanges: [te] })
        setStatus(`undone: ${le.tactic}`)
        setLastEdit(undefined)
        await ec.revealLocation({ uri: te.textDocument.uri, range: { start: le.insertedRange.start, end: le.insertedRange.start } })
      },
      m => setStatus(`undo refused: ${m}`))
  }

  const copyText = (t: string) => { void ec.api.copyToClipboard(t) }
  // a click on the diagram supersedes every request in flight
  const onSelect = (f: (s: Selection | undefined) => Selection | undefined) => {
    if (!cancel('a new selection')) setCancelNote(undefined)
    setSel(s => f(s))
  }
  const range = sel && sel.scalar === undefined && sel.boundary === undefined ? rangeOf(sel.layers) : undefined
  // the cup/cap palette entry (the rigid template): on a strand of a monoidal goal
  const cupCapAt = sel && scene && sel.boundary !== undefined && sel.wire !== undefined &&
    sel.scalar === undefined && scene.goals[sel.goal]?.mode === 'monoidal' ? sel : undefined
  const cupCaps = (cands ?? []).filter(c => c.action.kind === 'cupcap')
  const goals = scene ? scene.goals.filter(g => focus === undefined || g.index === focus) : []
  // inside a block only block steps can be inserted; the other checked moves are counted
  const shown = props.block ? (cands ?? []).filter(c => c.block !== undefined) : (cands ?? [])
  const lineOnly = props.block ? (cands ?? []).length - shown.length : 0

  return (
    <details open className="diagram-panel" data-testid="diagram-panel" data-snapshot={scene?.snapshot ?? ''}
        data-cancelled={counts.cancelled} data-discarded={counts.discarded} data-busy={busy ? 'true' : 'false'}
        data-doc-version={scene?.docVersion ?? ''}
        data-read-only={readOnly ? 'true' : 'false'}>
      <summary className="mv2 pointer">Diagram editor</summary>
      <div className="ml1">
        {readOnly && <ReadOnlyNote reason={readOnly}
          what="Moves are still checked and shown; copy a step with ⧉ to use it in another file." />}
        {error && <div className="diagram-error" style={{ color: 'var(--vscode-errorForeground, #c00)' }}>{error}</div>}
        {!scene && !error && <div>Loading diagram…</div>}
        {scene && scene.goals.length === 0 && <div>No goals.</div>}
        {scene && <ViewControls view={view} setView={setView} extra={<>
          {scene.goals.length > 1 && <span>
            goals:{' '}
            <button data-testid="goals-all" disabled={focus === undefined} onClick={() => setFocus(undefined)}>all</button>
            {scene.goals.map(g => <button key={g.index} data-testid={`goal-${g.index}`} disabled={focus === g.index}
              onClick={() => setFocus(g.index)}>{g.index + 1}</button>)}
          </span>}
          {range && !slice && <button data-testid="slice" onClick={() => setSlice({ goal: sel!.goal, side: sel!.side, i: range[0], j: range[1] })}
            title="show only the selected layers">slice {range[0]}..{range[1]}</button>}
          {slice && <button data-testid="unslice" onClick={() => setSlice(undefined)}>show all layers</button>}
        </>} />}
        {scene && <div className="diagram-goals" style={{ display: 'flex', flexWrap: 'wrap', gap: 8, alignItems: 'flex-start' }}>
          {goals.map(g =>
            <Pane key={g.index} view={view} setView={setView} testid={`pane-${g.index}`}>
              {scene.goals.length > 1 && <div style={{ fontSize: 11, opacity: 0.8 }}>goal {g.index + 1} of {scene.goals.length}</div>}
              <GoalView g={g} sel={sel} view={view} slice={slice} onSelect={onSelect} onInfo={setStatus} />
            </Pane>)}
        </div>}
        {scene && <div className="diagram-palette" style={{ marginTop: 6 }}>
          Rules: {scene.palette.length === 0 ? <i>none written (<code>diagram? [rule, …]</code>)</i> :
            scene.palette.map((r, k) => <code key={k} style={{ marginRight: 8 }}>{r}</code>)}
          {(scene.registryLaws ?? 0) > 0 && <span style={{ opacity: 0.8 }}> + {scene.registryLaws} template laws</span>}
        </div>}
        {sel && <div className="diagram-selection" style={{ marginTop: 6 }}>
          {describeSelection(sel)} (shift-click: range, ctrl-click: add a layer, drag: region, click a strand: insert).
        </div>}
        {cupCapAt && <div className="diagram-palette-entries" style={{ marginTop: 6 }}>
          Palette:{' '}
          <button data-testid="palette-cupcap" disabled={!!readOnly}
            title={readOnly ? `edits are unavailable: ${readOnly}` : 'insert a cup and a cap (a snake) on the selected strand, pairing it with a dual'}
            onClick={() => apply({ kind: 'cupcap', side: cupCapAt.side, i: cupCapAt.boundary!, j: cupCapAt.boundary!,
              rule: 0, symm: false, wire: cupCapAt.wire }, cupCapAt.goal, 'cup/cap')}>cup/cap</button>
          {cands && <span style={{ marginLeft: 6, fontSize: 11, opacity: 0.8 }}>
            {cupCaps.length === 0 ? 'no dual of this strand' :
              `${cupCaps.length} pairing${cupCaps.length === 1 ? '' : 's'} below`}</span>}
        </div>}
        {unlicensed && <div className="diagram-unlicensed" data-testid="unlicensed"
          style={{ marginTop: 6, color: 'var(--vscode-errorForeground, #c00)' }}>
          {unlicensed} <span style={{ opacity: 0.8 }}>(the source is unchanged)</span>
        </div>}
        {sel && !cands && <div>Checking moves…</div>}
        {cands && cands.length === 0 && <div className="diagram-no-moves">No checked move applies to this selection.</div>}
        {props.block && cands && cands.length > 0 && <div className="diagram-block-note" data-testid="block-note"
          style={{ fontSize: 11, opacity: 0.8 }}>
          Block steps (the marker is inside <code>diagram conventional</code>).
          {lineOnly > 0 && ` ${lineOnly} further checked move${lineOnly === 1 ? '' : 's'} need${lineOnly === 1 ? 's' : ''} a tactic line outside the block.`}
        </div>}
        {shown.length > 0 && <ul className="diagram-candidates">
          {shown.map((c, k) => <li key={k} style={{ marginBottom: 4 }}>
            {props.block
              ? <button disabled={!!readOnly} data-block={c.block} data-tactic={c.result.tactic} data-kind={c.action.kind}
                  title={readOnly ? `edits are unavailable: ${readOnly}` : `checked as: ${c.result.tactic}`}
                  onClick={() => apply(c.action, sel!.goal, c.block!)}>Insert step</button>
              : <button disabled={!!readOnly} data-tactic={c.result.tactic} data-kind={c.action.kind}
                  title={readOnly ? `edits are unavailable: ${readOnly}` : undefined}
                  onClick={() => apply(c.action, sel!.goal, c.result.tactic)}>Insert</button>}{' '}
            {c.action.kind === 'cupcap' && <span className="diagram-cupcap-tag" style={{ fontSize: 11, opacity: 0.8 }}>cup/cap </span>}
            <code>{props.block ? c.block : c.result.tactic}</code>{' '}
            <a className="pointer" title="copy the step" onClick={() => copyText(props.block ? c.block! : c.result.tactic)}>⧉</a>
            <div style={{ marginLeft: 16, opacity: 0.8 }}>
              {c.result.after.length === 0 ? 'closes the goal' :
                c.result.after.map(a => <div key={a.index} className="font-code">⊢ {a.goal}</div>)}
            </div>
          </li>)}
        </ul>}
        {cands && rejected.length > 0 && <div className="diagram-rejected" data-testid="rejected" style={{ marginTop: 6 }}>
          <div style={{ fontSize: 11, opacity: 0.8 }}>
            Rejected (not inserted; the source is unchanged):</div>
          <ul style={{ margin: '2px 0' }}>
            {rejected.map((r, k) => <li key={k} className="diagram-rejected-move" data-code={r.code}
                data-tactic={r.tactic} data-kind={r.action.kind} aria-disabled="true"
                style={{ marginBottom: 4, opacity: 0.55 }}>
              <code style={{ textDecoration: 'line-through' }}>{props.block && r.block ? r.block : r.tactic}</code>
              <div style={{ marginLeft: 16 }} className="diagram-rejected-reason">
                <code>[{r.code}]</code> {r.message}</div>
            </li>)}
          </ul>
        </div>}
        <div style={{ marginTop: 6 }}>
          <button disabled={!lastEdit || !!readOnly} onClick={() => { void undo() }} data-testid="undo">Undo last step</button>
          <span className="diagram-status" data-testid="status" style={{ marginLeft: 8 }}>{status}</span>
        </div>
        {cancelNote && <div className="diagram-cancelled" data-testid="cancelled" role="status"
          style={{ marginTop: 4, fontSize: 11, opacity: 0.85 }}>{cancelNote}</div>}
      </div>
    </details>)
}

/** Before → after diagrams of one step of an existing proof. */
function StepView({ st, view, uri, open, onReplace }: {
  st: ProofStep; view: ViewSettings; uri: string; open: boolean
  /** offer "replace from here" (tactic blocks) */
  onReplace?: () => void
}) {
  const ec = React.useContext(EditorContext)
  const goTo = () => { void ec.revealLocation({ uri, range: { start: st.range.start, end: st.range.start } }) }
  const small = { ...view, zoom: view.zoom * 0.75 }
  const sides = (g: GoalScene) => <GoalView g={g} view={small} readOnly compact />
  return (
    <details open={open} className="diagram-step" data-testid="proof-step" data-current={st.current ? 'true' : 'false'}
        style={{ borderLeft: st.current ? '3px solid #1f77b4' : '3px solid transparent', paddingLeft: 4, marginBottom: 4 }}>
      <summary className="pointer">
        <code onClick={e => { e.preventDefault(); goTo() }} title="go to this step">{st.text}</code>
        {st.structuralOnly && <span data-testid="structural-only" style={{ marginLeft: 6, fontSize: 11, opacity: 0.75 }}>(structural only)</span>}
        {st.error && <span style={{ marginLeft: 6, fontSize: 11, color: 'var(--vscode-errorForeground, #c00)' }}>{st.error}</span>}
        {onReplace && !st.error && <button data-testid="replace-from" style={{ marginLeft: 6, fontSize: 11 }}
          title="find a checked diagram-tactic script for this step and the rest of the block"
          onClick={e => { e.preventDefault(); onReplace() }}>replace from here</button>}
      </summary>
      {st.relation && <div style={{ display: 'flex', gap: 6, alignItems: 'center' }} data-testid="calc-relation">
        {st.relation.error ? <span>{st.relation.error}</span> : sides(st.relation)}
      </div>}
      {st.kind === 'tactic' && !st.error && <div style={{ display: 'flex', gap: 10, alignItems: 'flex-start', flexWrap: 'wrap' }}>
        <div data-testid="before"><div style={{ fontSize: 11, opacity: 0.8 }}>before{st.goalsBefore > 1 ? ` (${st.goalsBefore} goals)` : ''}</div>
          {st.before.length ? sides(st.before[0]) : <i>no goals</i>}</div>
        <div style={{ fontSize: 18, alignSelf: 'center' }}>⟶</div>
        <div data-testid="after"><div style={{ fontSize: 11, opacity: 0.8 }}>after{st.goalsAfter > 1 ? ` (${st.goalsAfter} goals)` : ''}</div>
          {st.after.length ? st.after.map(g => <div key={g.index}>{sides(g)}</div>) : <i>goal closed</i>}</div>
      </div>}
    </details>)
}

/** The read-only proof reader: steps around the cursor with their diagrams. */
function ProofReader(props: Props) {
  const rs = useRpcSession()
  const [pv, setPv] = React.useState<ProofView | undefined>()
  const [error, setError] = React.useState<string | undefined>()
  const [view, setView] = React.useState<ViewSettings>({ structural: false, zoom: 1 })
  const [all, setAll] = React.useState(false)
  const [repl, setRepl] = React.useState<{ key: string; r?: Replacement; error?: string; applied?: boolean } | undefined>()
  const ec = React.useContext(EditorContext)
  const pos = props.pos
  // bumped when the server refuses the view as stale: the steps are requested again
  const [reload, setReload] = React.useState(0)
  const [rstatus, setRstatus] = React.useState('')
  // a search in flight is cancelled by a new search or an edit of the document, with feedback
  const { inf, cancel, counts } = useInflight(pos.uri, msg => setRstatus(msg))
  const replace = (section: number, fromStep: number) => {
    if (!pv) return
    const key = `${section}.${fromStep}`
    cancel('a new search')
    const t = inf.begin('search', `the search for a replacement from step ${fromStep + 1}`)
    setRepl({ key })
    rs.call<any, Replacement>(NS + 'rpcReplaceBlock', {
      protocol: PROTOCOL_VERSION, snapshot: pv.snapshot, section, fromStep,
    }).then(r => { if (inf.settle(t)) setRepl({ key, r }) }, e => {
      if (!inf.settle(t)) return
      const m = errMsg(e)
      if (needsNewView(m)) { setRepl({ key, error: `${m} (the view is being refreshed; nothing was edited)` }); setReload(n => n + 1) }
      else setRepl({ key, error: m })
    })
  }
  const applyRepl = async () => {
    if (!repl?.r?.edit || pv?.readOnly) return
    try {
      await ec.api.applyEdit({ documentChanges: [repl.r.edit] })
      setRepl({ ...repl, applied: true })
    } catch (e) { setRepl({ ...repl, error: `refused: ${errMsg(e)}` }) }
  }
  React.useEffect(() => {
    let cancelled = false
    rs.call<any, ProofView>(NS + 'rpcProofSteps', { protocol: PROTOCOL_VERSION, position: { line: pos.line, character: pos.character } })
      .then(v => {
        if (cancelled) return
        const bad = v.schema !== 'diagram.proof' || v.version !== 1 ? 'unsupported proof view' :
          validateGoals(v.sections.flatMap(s => s.steps.flatMap(st => [...st.before, ...st.after, ...(st.relation ? [st.relation] : [])])))
        if (bad) { setError(bad); setPv(undefined) } else { setError(v.error); setPv(v) }
      })
      .catch(e => { if (!cancelled) { setError(errMsg(e)); setPv(undefined) } })
    return () => { cancelled = true }
  }, [rs, pos.uri, pos.line, pos.character, reload])
  const replView = (key: string) => repl && repl.key === key &&
    <div data-testid="replacement" style={{ border: '1px solid rgba(128,128,128,0.35)', borderRadius: 4, padding: 4, margin: '4px 0' }}>
      {!repl.r && !repl.error && <div>Searching for diagram moves…</div>}
      {repl.error && <div>{repl.error}</div>}
      {repl.r && !repl.r.ok && <div data-testid="replacement-error">No replacement: {repl.r.error}</div>}
      {repl.r && repl.r.ok && <>
        <div style={{ fontSize: 11, opacity: 0.8 }}>checked diagram-tactic script (replaces lines {repl.r.range.start.line + 1}–{repl.r.range.end.line + 1}):</div>
        <pre className="font-code" data-testid="replacement-script" style={{ margin: '2px 0' }}>{repl.r.script.join('\n')}</pre>
        <details><summary className="pointer" style={{ fontSize: 11 }}>step by step</summary>
          <ul style={{ fontSize: 11 }}>{repl.r.steps.map((st, i) => <li key={i}><code>{st.original}</code> ↦ {st.lines.length ?
            <code>{st.lines.join('; ')}</code> : <i>structural only (dropped)</i>}</li>)}</ul></details>
        <button data-testid="replacement-copy" onClick={() => { void ec.api.copyToClipboard(repl.r!.newText) }}>copy</button>{' '}
        <button data-testid="replacement-apply" disabled={repl.applied || !!pv?.readOnly || !repl.r.edit} onClick={() => { void applyRepl() }}
          title={pv?.readOnly ? `edits are unavailable: ${pv.readOnly}` : 'replace the block in this document (use a copy of the original file)'}>apply to this file</button>
        {repl.applied && <span style={{ marginLeft: 6 }}>applied</span>}
      </>}
    </div>
  return (
    <details open className="diagram-reader" data-testid="diagram-reader"
        data-cancelled={counts.cancelled} data-discarded={counts.discarded} data-read-only={pv?.readOnly ? 'true' : 'false'}>
      <summary className="mv2 pointer">Diagram proof reader</summary>
      <div className="ml1">
        {pv?.readOnly && <ReadOnlyNote reason={pv.readOnly} what="Replacements are still found and can be copied." />}
        {rstatus && <div data-testid="reader-status" style={{ fontSize: 11, opacity: 0.8 }}>{rstatus}</div>}
        <ViewControls view={view} setView={setView} extra={
          <label><input type="checkbox" checked={all} onChange={e => setAll(e.target.checked)} data-testid="expand-all" /> expand all</label>} />
        {error && <div style={{ opacity: 0.8 }}>{error}</div>}
        {!pv && !error && <div>Loading…</div>}
        {pv && pv.sections.map((s, k) =>
          <div key={k} className="diagram-section" data-testid={`section-${s.kind}`} style={{ marginBottom: 8 }}>
            <div style={{ fontSize: 11, opacity: 0.8 }}>{s.kind === 'calc' ? 'calc chain' : 'tactic block'}, lines {s.range.start.line + 1}–{s.range.end.line + 1} ({s.steps.length} steps)
              {s.kind === 'calc' && <button data-testid="replace-chain" style={{ marginLeft: 6, fontSize: 11 }}
                onClick={() => replace(k, 0)}>replace the chain</button>}</div>
            {s.kind === 'calc' && replView(`${k}.0`)}
            <Pane view={view} setView={setView}>
              {s.steps.map((st, j) => <React.Fragment key={`${k}.${j}.${all}`}>
                <StepView st={st} view={view} uri={pos.uri} open={all || st.current}
                  onReplace={s.kind === 'tactics' ? () => replace(k, j) : undefined} />
                {s.kind === 'tactics' && replView(`${k}.${j}`)}
              </React.Fragment>)}
            </Pane>
          </div>)}
      </div>
    </details>)
}

export default function DiagramPanel(props: Props & { view?: any; title?: string; dim?: number }) {
  if (props.view !== undefined) return <DiagramViewer key={`${props.pos?.uri}#${props.view}`} {...props} view={props.view} title={props.title ?? ''} dim={props.dim ?? 0} />
  if (props.marker) return <DiagramEditor {...props} marker={props.marker} />
  return <ProofReader {...props} />
}
