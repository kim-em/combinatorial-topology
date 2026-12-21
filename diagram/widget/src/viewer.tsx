/*
 * The n-dimensional viewer (`#diagram_view`, widget module `Diagram.Widget.DiagramView`): a
 * nested axis and height navigator over the slices of an internal diagram, fetched lazily
 * through `Diagram.Widget.rpcSlice`.  Superseded requests are ignored.
 */
import * as React from 'react'
import { useRpcSession } from '@leanprover/infoview'
import type { PanelWidgetProps } from '@leanprover/infoview'
import { NScene, validateNScene, heightName, breadcrumbs, listView } from './nscene'
import { PROTOCOL_VERSION } from './scene'

export type ViewerProps = PanelWidgetProps & { view: any; title: string; dim: number }

function errMsg(e: any): string {
  if (e && typeof e === 'object' && 'message' in e) return String(e.message)
  return String(e)
}

/** Fetch the scene at `path`, ignoring answers to superseded requests. */
export function useNScene(view: any, path: number[], maxDim = 3): { scene?: NScene; error?: string } {
  const rs = useRpcSession()
  const [st, setSt] = React.useState<{ scene?: NScene; error?: string }>({})
  const key = path.join(',')
  React.useEffect(() => {
    let cancelled = false
    rs.call<any, NScene>('Diagram.Widget.rpcSlice', { protocol: PROTOCOL_VERSION, view, path, maxDim })
      .then(s => {
        if (cancelled) return
        const bad = validateNScene(s)
        setSt(bad ? { error: bad } : { scene: s, error: s.error })
      })
      .catch(e => { if (!cancelled) setSt({ error: errMsg(e) }) })
    return () => { cancelled = true }
  }, [rs, view, key, maxDim])
  return st
}

export function DiagramViewer(props: ViewerProps) {
  const [path, setPath] = React.useState<number[]>([])
  const { scene, error } = useNScene(props.view, path)
  return (
    <details open className="diagram-viewer" data-testid="diagram-viewer">
      <summary className="mv2 pointer">Diagram viewer: <code>{props.title}</code> ({props.dim}-diagram)</summary>
      <div className="ml1">
        {error && <div data-testid="viewer-error" style={{ opacity: 0.8 }}>{error}</div>}
        {!scene && !error && <div>Loading…</div>}
        {scene && <>
          <div data-testid="breadcrumbs" style={{ fontSize: 11, opacity: 0.8 }}>
            <button data-testid="crumb-root" onClick={() => setPath([])}>{scene.title}</button>{' '}
            {breadcrumbs(scene.axes) || 'whole diagram'}
          </div>
          {scene.axes.map(a =>
            <div key={a.depth} data-testid={`axis-${a.depth}`} style={{ display: 'flex', gap: 4, alignItems: 'center', margin: '2px 0' }}>
              <span style={{ minWidth: 52 }}>dim {a.dim}</span>
              <select data-testid={`axis-select-${a.depth}`} value={a.locked ?? ''}
                onChange={e => {
                  const v = e.target.value
                  setPath(v === '' ? path.slice(0, a.depth) : [...path.slice(0, a.depth), Number(v)])
                }}>
                <option value="">(free)</option>
                {Array.from({ length: a.heights }, (_, h) =>
                  <option key={h} value={h}>{heightName(h)}{a.events.includes(h) ? ` · ${a.eventLabels[a.events.indexOf(h)]}` : ''}</option>)}
              </select>
            </div>)}
          {scene.slice && <ul data-testid="list-view" style={{ fontSize: 11 }}>
            {listView(scene).map((l, i) => <li key={i} className="font-code">{l}</li>)}
          </ul>}
          {scene.slice?.truncated && <div>This slice is too large to send; lock another coordinate.</div>}
        </>}
      </div>
    </details>)
}
