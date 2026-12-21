/*
 * Diagram editor panel (U0 spike).
 *
 * Loaded by the Lean InfoView as the widget module `Diagram.Widget.DiagramPanel`.  `react`,
 * `react/jsx-runtime` and `@leanprover/infoview` are *external*: the InfoView supplies its own
 * copies through its import map, so there is exactly one React in the page (a bundled second copy
 * would break hooks).
 *
 * The panel never sends code to the server: it sends typed `EditAction`s, and the server answers
 * with checked tactic lines and versioned `TextDocumentEdit`s.
 */
import * as React from 'react'
import { EditorContext, useRpcSession } from '@leanprover/infoview'
import type { PanelWidgetProps } from '@leanprover/infoview'
import {
  PROTOCOL_VERSION, Scene, GoalScene, Side, Selection, validateScene, layoutSide,
  segmentPath, wireColour, clickLayer, structuralGlyph,
} from './scene'

interface LspPosition { line: number; character: number }
interface LspRange { start: LspPosition; end: LspPosition }
interface TextDocumentEdit {
  textDocument: { uri: string; version: number | null }
  edits: { range: LspRange; newText: string }[]
}
interface EditAction { kind: string; side: string; i: number; j: number; rule: number; symm: boolean }
interface CheckResult { tactic: string; ok: boolean; error?: string; after: GoalScene[] }
interface Candidate { action: EditAction; result: CheckResult }
interface PlannedEdit {
  protocol: number; tactic: string; edit: TextDocumentEdit; newSelection: LspRange
  insertedRange: LspRange; insertedText: string
}

type Props = PanelWidgetProps & { marker: LspRange }

const NS = 'Diagram.Widget.'

function errMsg(e: any): string {
  if (e && typeof e === 'object' && 'message' in e) return String(e.message)
  return String(e)
}

function SideView({ side, goal, sel, onClick }: {
  side: Side; goal: number; sel?: Selection
  onClick: (side: string, k: number, extend: boolean) => void
}) {
  if (side.error)
    return <div className="diagram-side-error" data-side={side.name}>{side.name}: {side.error}</div>
  const L = layoutSide(side)
  const wireById = new Map(side.wires.map(w => [w.id, w]))
  const isSel = (k: number) => sel && sel.goal === goal && sel.side === side.name && sel.i <= k && k <= sel.j
  return (
    <svg width={L.width} height={L.height} viewBox={`0 0 ${L.width} ${L.height}`}
        role="img" aria-label={`${side.name} string diagram`} data-side={side.name}
        style={{ display: 'block', flex: 'none' }}>
      {L.segments.map((s, k) => {
        const w = wireById.get(s.wire)
        return <path key={`s${k}`} d={segmentPath(s)} fill="none"
          stroke={wireColour(w?.label ?? '', w?.sort ?? 'C')}
          strokeWidth={w?.sort === 'D' ? 5 : 2.2} data-wire={s.wire}>
          <title>{w?.label}</title>
        </path>
      })}
      {L.sourceLabels.map(l => <text key={`src${l.wire}`} x={l.x + 4} y={l.y + 9} fontSize={11}
        fill="var(--vscode-editor-foreground, #333)">{wireById.get(l.wire)?.label}</text>)}
      {L.targetLabels.map(l => <text key={`tgt${l.wire}`} x={l.x + 4} y={l.y} fontSize={11}
        fill="var(--vscode-editor-foreground, #333)">{wireById.get(l.wire)?.label}</text>)}
      {L.nodes.map(n => {
        const k = n.layer.index
        const selected = isSel(k)
        const fill = n.layer.kind === 'scalar' ? '#fde9c8' : n.layer.kind === 'structural' ? '#ddd' : '#e8f0fb'
        const label = n.layer.kind === 'structural' ? structuralGlyph(n.layer.label) : n.layer.label
        return (
          <g key={`n${k}`} className="diagram-node" data-layer={k} data-side={side.name}
              tabIndex={0} role="button" aria-pressed={selected ? 'true' : 'false'}
              aria-label={`layer ${k}: ${n.layer.term}`}
              style={{ cursor: 'pointer' }}
              onClick={e => onClick(side.name, k, e.shiftKey)}
              onKeyDown={e => { if (e.key === 'Enter' || e.key === ' ') onClick(side.name, k, e.shiftKey) }}>
            <title>{`${k}: ${n.layer.term}`}</title>
            <rect x={n.x - n.w / 2} y={n.y - n.h / 2} width={n.w} height={n.h} rx={5}
              fill={fill} stroke={selected ? '#d62728' : '#555'} strokeWidth={selected ? 2.5 : 1} />
            {n.layer.kind !== 'structural' &&
              <text x={n.x} y={n.y + 4} textAnchor="middle" fontSize={12} fill="#111">{label}</text>}
            {n.layer.kind === 'structural' &&
              <text x={n.x + n.w / 2 + 3} y={n.y + 4} fontSize={10} fill="#666">{label}</text>}
          </g>)
      })}
    </svg>)
}

function GoalView({ g, sel, onClick }: {
  g: GoalScene; sel?: Selection; onClick: (goal: number, side: string, k: number, extend: boolean) => void
}) {
  return (
    <div className="diagram-goal" data-goal={g.index} data-fingerprint={g.fingerprint}>
      <div className="font-code" style={{ whiteSpace: 'pre-wrap', marginBottom: 4 }}>{g.goal}</div>
      {g.error ? <div className="diagram-goal-error">{g.error}</div> :
        <div style={{ display: 'flex', alignItems: 'center', gap: 8, overflowX: 'auto' }}>
          {g.sides.map((s, k) => <React.Fragment key={s.name}>
            {k > 0 && <span style={{ fontSize: 18 }}>=</span>}
            <SideView side={s} goal={g.index} sel={sel}
              onClick={(side, layer, ext) => onClick(g.index, side, layer, ext)} />
          </React.Fragment>)}
        </div>}
      <details>
        <summary className="pointer">Layers (text)</summary>
        {g.sides.map(s => <ol key={s.name} className="diagram-layer-list" data-side={s.name}>
          {s.name}{s.layers.map(l => <li key={l.index}>{l.term}</li>)}</ol>)}
      </details>
    </div>)
}

export default function DiagramPanel(props: Props) {
  const rs = useRpcSession()
  const ec = React.useContext(EditorContext)
  const [scene, setScene] = React.useState<Scene | undefined>()
  const [error, setError] = React.useState<string | undefined>()
  const [sel, setSel] = React.useState<Selection | undefined>()
  const [cands, setCands] = React.useState<Candidate[] | undefined>()
  const [status, setStatus] = React.useState<string>('')
  const [lastEdit, setLastEdit] = React.useState<PlannedEdit | undefined>()
  const [busy, setBusy] = React.useState(false)

  // (Re)load the scene whenever the goals or the marker change.  The InfoView may re-render the
  // panel with equal goals; the selection survives as long as its goal's fingerprint is unchanged.
  const sceneRef = React.useRef<Scene | undefined>()
  React.useEffect(() => {
    let cancelled = false
    rs.call<any, Scene>(NS + 'rpcScene', { protocol: PROTOCOL_VERSION, goals: props.goals, marker: props.marker })
      .then(s => {
        if (cancelled) return
        const bad = validateScene(s)
        const old = sceneRef.current
        const same = (g: number) => !bad && old !== undefined &&
          old.goals[g]?.fingerprint === s.goals[g]?.fingerprint
        setSel(cur => cur && same(cur.goal) ? cur : undefined)
        if (bad) { setError(bad); setScene(undefined); sceneRef.current = undefined }
        else { setError(s.error); setScene(s); sceneRef.current = s }
      })
      .catch(e => { if (!cancelled) { setError(errMsg(e)); setScene(undefined) } })
    return () => { cancelled = true }
  }, [rs, props.goals, props.marker])

  // Ask for checked candidates whenever the selection changes.
  React.useEffect(() => {
    if (!sel || !scene) { setCands(undefined); return }
    let cancelled = false
    const g = scene.goals[sel.goal]
    setCands(undefined)
    rs.call<any, { candidates: Candidate[]; error?: string }>(NS + 'rpcSuggest', {
      protocol: PROTOCOL_VERSION, goals: props.goals, marker: props.marker, goalIndex: sel.goal,
      fingerprint: g.fingerprint, side: sel.side, i: sel.i, j: sel.j,
    }).then(r => {
      if (cancelled) return
      setCands(r.candidates)
      if (r.error) setStatus(r.error)
    }).catch(e => { if (!cancelled) setStatus(errMsg(e)) })
    return () => { cancelled = true }
  }, [sel, scene])

  const apply = async (a: EditAction, goalIndex: number) => {
    if (!scene) return
    setBusy(true)
    try {
      const pe = await rs.call<any, PlannedEdit>(NS + 'rpcPrepareEdit', {
        protocol: PROTOCOL_VERSION, docVersion: scene.docVersion, goals: props.goals,
        marker: props.marker, goalIndex, fingerprint: scene.goals[goalIndex].fingerprint, action: a,
      })
      await ec.api.applyEdit({ documentChanges: [pe.edit] })
      setLastEdit(pe)
      setStatus(`inserted: ${pe.tactic}`)
      await ec.revealLocation({ uri: pe.edit.textDocument.uri, range: pe.newSelection })
    } catch (e) {
      setStatus(`refused: ${errMsg(e)}`)
    } finally { setBusy(false) }
  }

  const undo = async () => {
    if (!lastEdit) return
    setBusy(true)
    try {
      const te = await rs.call<any, TextDocumentEdit>(NS + 'rpcPrepareUndo', {
        protocol: PROTOCOL_VERSION, insertedRange: lastEdit.insertedRange, insertedText: lastEdit.insertedText,
      })
      await ec.api.applyEdit({ documentChanges: [te] })
      setStatus(`undone: ${lastEdit.tactic}`)
      setLastEdit(undefined)
      await ec.revealLocation({ uri: te.textDocument.uri, range: { start: lastEdit.insertedRange.start, end: lastEdit.insertedRange.start } })
    } catch (e) {
      setStatus(`undo refused: ${errMsg(e)}`)
    } finally { setBusy(false) }
  }

  const copyText = (t: string) => { void ec.api.copyToClipboard(t) }

  return (
    <details open className="diagram-panel" data-testid="diagram-panel">
      <summary className="mv2 pointer">Diagram editor</summary>
      <div className="ml1">
        {error && <div className="diagram-error" style={{ color: 'var(--vscode-errorForeground, #c00)' }}>{error}</div>}
        {!scene && !error && <div>Loading diagram…</div>}
        {scene && scene.goals.length === 0 && <div>No goals.</div>}
        {scene && scene.goals.map(g =>
          <GoalView key={g.index} g={g} sel={sel}
            onClick={(goal, side, k, ext) => setSel(clickLayer(sel, goal, side, k, ext))} />)}
        {scene && <div className="diagram-palette" style={{ marginTop: 6 }}>
          Rules: {scene.palette.length === 0 ? <i>none (write <code>diagram? [rule, …]</code>)</i> :
            scene.palette.map((r, k) => <code key={k} style={{ marginRight: 8 }}>{r}</code>)}
        </div>}
        {sel && <div className="diagram-selection" style={{ marginTop: 6 }}>
          Selected {sel.side} layers {sel.i}..{sel.j} (shift-click to extend).
        </div>}
        {sel && !cands && <div>Checking moves…</div>}
        {cands && cands.length === 0 && <div className="diagram-no-moves">No checked move applies to this selection.</div>}
        {cands && cands.length > 0 && <ul className="diagram-candidates">
          {cands.map((c, k) => <li key={k} style={{ marginBottom: 4 }}>
            <button disabled={busy} data-tactic={c.result.tactic}
              onClick={() => apply(c.action, sel!.goal)}>Insert</button>{' '}
            <code>{c.result.tactic}</code>{' '}
            <a className="pointer" title="copy the step" onClick={() => copyText(c.result.tactic)}>⧉</a>
            <div style={{ marginLeft: 16, opacity: 0.8 }}>
              {c.result.after.length === 0 ? 'closes the goal' :
                c.result.after.map(a => <div key={a.index} className="font-code">⊢ {a.goal}</div>)}
            </div>
          </li>)}
        </ul>}
        <div style={{ marginTop: 6 }}>
          <button disabled={busy || !lastEdit} onClick={undo} data-testid="undo">Undo last step</button>
          <span className="diagram-status" data-testid="status" style={{ marginLeft: 8 }}>{status}</span>
        </div>
      </div>
    </details>)
}
