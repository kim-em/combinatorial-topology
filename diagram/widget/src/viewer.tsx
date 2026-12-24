/*
 * The n-dimensional viewer (`#diagram_view`, widget module `Diagram.Widget.DiagramView`): a
 * slice explorer over an internal diagram, fetched lazily through `Diagram.Widget.rpcSlice`.
 *
 * - The navigator is nested: one row per axis, outermost first. Locking a height on an axis
 *   slices there and opens the next axis. The breadcrumbs show the locked coordinates and
 *   unlock back to any level.
 * - A slice of dimension ≤ 2 is drawn as SVG from the shared buffers (`./geom`). A slice of
 *   dimension 3 is shown as its row of 2-dimensional frames, one per height of its free axis.
 *   Each frame is fetched on its own, and clicking a frame locks it.
 * - Every slice drawn is the server's slice (`Diag.slices`); nothing is interpolated.
 * - Clicking a vertex or a wire selects its occurrence: its coordinate in the whole diagram.
 * - Superseded requests are ignored.
 */
import * as React from 'react'
import { EditorContext, useRpcSession } from '@leanprover/infoview'
import type { PanelWidgetProps } from '@leanprover/infoview'
import { NScene, NAxis, validateNScene, heightName, breadcrumbs, listView, genName } from './nscene'
import { buildBuffers, genColour, Buffers } from './geom'
import { PROTOCOL_VERSION } from './scene'
import { Gl3D } from './view3d'
import { useInflight } from './inflight'

/** The user asks for reduced motion (`prefers-reduced-motion: reduce`), followed live. */
export function useReducedMotion(): boolean {
  const q = React.useMemo(() => typeof window !== 'undefined' && window.matchMedia
    ? window.matchMedia('(prefers-reduced-motion: reduce)') : undefined, [])
  const [reduce, setReduce] = React.useState(q?.matches ?? false)
  React.useEffect(() => {
    if (!q) return
    const f = () => setReduce(q.matches)
    f()
    q.addEventListener?.('change', f)
    return () => q.removeEventListener?.('change', f)
  }, [q])
  return reduce
}

/** Under reduced motion a movie plays at most one frame per second (and never by itself). */
export const REDUCED_MOTION_MAX_SPEED = 1

export type ViewerProps = PanelWidgetProps & { view: any; title: string; dim: number; edit?: boolean; closed?: boolean }

const FG = 'var(--vscode-editor-foreground, #333)'

function errMsg(e: any): string {
  if (e && typeof e === 'object' && 'message' in e) return String(e.message)
  return String(e)
}

/** Answers already received, per view (bounded): slices of one checked code never change. */
const sceneCache = new Map<string, NScene>()
const CACHE_MAX = 512
const cacheKey = (view: any, path: number[], maxDim: number) => `${JSON.stringify(view)}|${path.join(',')}/${maxDim}`

/** Fetch the scene at `path`, ignoring answers to superseded requests. */
export function useNScene(view: any, path: number[], maxDim = 2): { scene?: NScene; error?: string } {
  const rs = useRpcSession()
  const [st, setSt] = React.useState<{ scene?: NScene; error?: string; key?: string }>({})
  const key = cacheKey(view, path, maxDim)
  const cached = sceneCache.get(key)
  React.useEffect(() => {
    if (sceneCache.has(key)) return
    let cancelled = false
    rs.call<any, NScene>('Diagram.Widget.rpcSlice', { protocol: PROTOCOL_VERSION, view, path, maxDim })
      .then(s => {
        if (cancelled) return
        const bad = validateNScene(s)
        if (!bad && !s.error) {
          if (sceneCache.size >= CACHE_MAX) sceneCache.delete(sceneCache.keys().next().value!)
          sceneCache.set(key, s)
        }
        setSt(bad ? { error: bad, key } : { scene: s, error: s.error, key })
      })
      .catch(e => { if (!cancelled) setSt({ error: errMsg(e), key }) })
    return () => { cancelled = true }
  }, [rs, key])
  if (cached) return { scene: cached }
  // never show the answer to another path
  return st.key === key ? st : {}
}

/** Display settings of the viewer (display transformations only: no stored data changes). */
export interface ViewerSettings { flip: boolean; zoom: number }

/** A selected occurrence. */
export interface Picked { occ: number[]; gen: number; dim: number; ports: string[] }

function pickedOf(s: NScene, b: Buffers, i: number): Picked {
  const p = s.slice!.points[i]
  const ports = s.slice!.edges.filter(e => (e.src === i || e.tgt === i) && e.port)
    .map(e => `${e.src === i ? 'out' : 'in'} ${e.port}`)
  void b
  return { occ: p.occ, gen: p.gen, dim: p.dim, ports: [...new Set(ports)] }
}

const sameOcc = (a?: number[], b?: number[]) => !!a && !!b && a.length === b.length && a.every((h, i) => h === b[i])

/** SVG of a slice of dimension ≤ 2, from the shared buffers. */
export function SliceSvg({ scene, settings, small, selected, onPick }: {
  scene: NScene; settings: ViewerSettings; small?: boolean; selected?: number[]
  onPick?: (p: Picked) => void
}) {
  const s = scene.slice!
  const b = React.useMemo(() => buildBuffers(s), [s])
  const z = settings.zoom * (small ? 0.55 : 1)
  const dx = 30 * z, dy = 24 * z, m = 16 * z
  const H = b.max[1] - b.min[1]
  const X = (i: number) => m + (b.pos[3 * i] - b.min[0]) * dx
  const Y = (i: number) => s.dim < 2 ? m : m + (settings.flip ? (b.max[1] - b.pos[3 * i + 1]) : (b.pos[3 * i + 1] - b.min[1])) * dy
  const w = 2 * m + (b.max[0] - b.min[0]) * dx + (small ? 16 : 40)
  const h = 2 * m + (s.dim < 2 ? 0 : Math.max(H * dy, 20 * z))
  const vertex = (i: number) => s.dim === 0 || b.codim[i] >= s.dim
  const pick = (i: number) => onPick?.(pickedOf(scene, b, i))
  const segs: React.ReactNode[] = []
  for (let k = 0; k < b.lines.length / 2; k++) {
    const i = b.lines[2 * k], j = b.lines[2 * k + 1], o = b.lineOwner[k]
    const occ = s.points[o].occ
    const sel = sameOcc(occ, selected)
    segs.push(<g key={`l${k}`} className="nslice-wire" data-occ={occ.join('.')} data-gen={genName(scene, b.lineGen[k])}
      onClick={onPick && (e => { e.stopPropagation(); pick(o) })} style={{ cursor: onPick ? 'pointer' : undefined }}>
      <line x1={X(i)} y1={Y(i)} x2={X(j)} y2={Y(j)} stroke={genColour(b.lineGen[k])} strokeWidth={(sel ? 5 : 3) * Math.max(z, 0.6)}
        strokeLinecap="round" />
      {onPick && <line x1={X(i)} y1={Y(i)} x2={X(j)} y2={Y(j)} stroke="transparent" strokeWidth={10} />}
    </g>)
  }
  // a 1-slice: its wires are its singular points, on one line
  const axis1 = s.dim === 1 && <line x1={m / 2} y1={m} x2={w - m / 2} y2={m} stroke={FG} strokeOpacity={0.25} strokeWidth={1} />
  // a wire point with no drawn segment (e.g. an identity diagram of height 0): a short stub
  const touched = new Set<number>(Array.from(b.lines))
  if (s.dim === 2) s.points.forEach((p, i) => {
    if (b.codim[i] !== 1 || touched.has(i)) return
    const sel = sameOcc(p.occ, selected)
    segs.push(<g key={`w${i}`} className="nslice-wire" data-occ={p.occ.join('.')} data-gen={genName(scene, p.gen)}
      onClick={onPick && (e => { e.stopPropagation(); pick(i) })} style={{ cursor: onPick ? 'pointer' : undefined }}>
      <line x1={X(i)} y1={Y(i) - 10 * z} x2={X(i)} y2={Y(i) + 10 * z} stroke={genColour(p.gen)} strokeWidth={(sel ? 5 : 3) * Math.max(z, 0.6)} strokeLinecap="round" />
      <rect x={X(i) - 5} y={Y(i) - 10 * z} width={10} height={20 * z} fill="transparent" />
    </g>)
  })
  const nodes: React.ReactNode[] = []
  s.points.forEach((p, i) => {
    if (!vertex(i) || (s.dim > 0 && b.codim[i] === 0)) return
    const sel = sameOcc(p.occ, selected)
    const name = genName(scene, p.gen)
    const r = (sel ? 8 : 6) * Math.max(z, 0.6), tx = small ? 6 : 9, hr = Math.max(r, tx + 1)
    nodes.push(<g key={`p${i}`} className="nslice-vertex" data-occ={p.occ.join('.')} data-gen={name}
      onClick={onPick && (e => { e.stopPropagation(); pick(i) })} style={{ cursor: onPick ? 'pointer' : undefined }}>
      <title>{`${name} (dim ${p.dim}) at ${p.occ.map(heightName).join(' ')}`}</title>
      {/* hit area: at least as wide as a wire's (10px) and reaching the label, so that the
          vertices (drawn above the wires) own every point between the dot and its name */}
      {onPick && <rect className="nslice-hit" x={X(i) - hr} y={Y(i) - hr} width={2 * hr} height={2 * hr} rx={hr / 2}
        fill="transparent" />}
      <circle cx={X(i)} cy={Y(i)} r={r} fill={genColour(p.gen)}
        stroke={sel ? FG : 'none'} strokeWidth={2} />
      <text x={X(i) + tx} y={Y(i) + 4} fontSize={small ? 9 : 12} fill={FG}>{name}</text>
    </g>)
  })
  return (
    <svg className="nslice" data-testid="slice-svg" data-path={scene.path.join('.')} data-dim={s.dim}
      width={Math.max(w, 24)} height={Math.max(h, 24)} style={{ display: 'block' }}>
      {axis1}{segs}{nodes}
    </svg>)
}

/** One 2-dimensional frame of a 3-slice, fetched on its own. */
function Frame({ view, path, label, settings, selected, onOpen, onPick }: {
  view: any; path: number[]; label: string; settings: ViewerSettings; selected?: number[]
  onOpen: () => void; onPick: (p: Picked) => void
}) {
  const { scene, error } = useNScene(view, path, 2)
  return (
    <div className="nslice-frame" data-testid={`frame-${path[path.length - 1]}`}
      style={{ border: '1px solid rgba(128,128,128,0.35)', borderRadius: 4, padding: 2 }}>
      <button style={{ fontSize: 11 }} onClick={onOpen} title="lock this height">{label}</button>
      {error && <div style={{ fontSize: 11 }}>{error}</div>}
      {scene?.slice && <SliceSvg scene={scene} settings={settings} small selected={selected} onPick={onPick} />}
    </div>)
}

function AxisRow({ a, path, setPath }: { a: NAxis; path: number[]; setPath: (p: number[]) => void }) {
  const lock = (h: number | undefined) =>
    setPath(h === undefined ? path.slice(0, a.depth) : [...path.slice(0, a.depth), h])
  const cur = a.locked
  return (
    <div data-testid={`axis-${a.depth}`} style={{ display: 'flex', gap: 4, alignItems: 'center', margin: '2px 0' }}>
      <span style={{ minWidth: 52 }}>dim {a.dim}</span>
      <button data-testid={`axis-prev-${a.depth}`} disabled={cur === undefined || cur === 0}
        onClick={() => lock(cur! - 1)} title="previous height">‹</button>
      <select data-testid={`axis-select-${a.depth}`} value={cur ?? ''}
        onChange={e => lock(e.target.value === '' ? undefined : Number(e.target.value))}>
        <option value="">(free)</option>
        {Array.from({ length: a.heights }, (_, h) =>
          <option key={h} value={h}>{heightName(h)}{a.events.includes(h) ? ` · ${a.eventLabels[a.events.indexOf(h)]}` : ''}</option>)}
      </select>
      <button data-testid={`axis-next-${a.depth}`} disabled={cur !== undefined && cur >= a.heights - 1}
        onClick={() => lock(cur === undefined ? 0 : cur + 1)} title="next height">›</button>
      <span style={{ fontSize: 11, opacity: 0.7 }}>{a.heights} heights, {a.events.length} event(s)</span>
    </div>)
}

/** The picture of the slice `scene` (at `path`): SVG for dimension ≤ 2, the row of its frames
for dimension 3. */
function SliceBody({ view, scene, path, settings, selected, onPick, onLock }: {
  view: any; scene: NScene; path: number[]; settings: ViewerSettings; selected?: number[]
  onPick: (p: Picked, s: NScene) => void; onLock?: (path: number[]) => void
}) {
  const free = scene.axes.find(a => a.locked === undefined)
  const sliceDim = scene.dim - path.length
  if (scene.slice?.truncated) return <div>This slice is too large to send; lock another coordinate.</div>
  if (scene.slice) return <SliceSvg scene={scene} settings={settings} selected={selected} onPick={p => onPick(p, scene)} />
  if (sliceDim === 3 && free)
    return <div data-testid="frames" style={{ display: 'flex', gap: 4, flexWrap: 'wrap', alignItems: 'flex-start' }}>
      {Array.from({ length: free.heights }, (_, h) => {
        const ev = free.events.indexOf(h)
        return <Frame key={`${path.join('.')}:${h}`} view={view} path={[...path, h]} settings={settings}
          label={`${heightName(h)}${ev >= 0 ? ` · ${free.eventLabels[ev]}` : ''}`}
          selected={selected} onOpen={() => onLock?.([...path, h])} onPick={p => onPick(p, scene)} />
      })}
    </div>
  return <div>Lock a height on an outer axis to see a slice.</div>
}

/** The next event height after `h` (wrapping when `loop`), or `undefined`. */
export function nextEvent(events: number[], h: number, loop: boolean): number | undefined {
  const after = events.find(e => e > h)
  return after !== undefined ? after : loop ? events[0] : undefined
}
export function prevEvent(events: number[], h: number, loop: boolean): number | undefined {
  const before = [...events].reverse().find(e => e < h)
  return before !== undefined ? before : loop ? events[events.length - 1] : undefined
}

const SPEEDS = [0.5, 1, 2, 4]

/** The movie of the free axis of the slice at `path`: each frame is the actual slice at one
height (fetched from the server, never interpolated); there is no transition between frames. */
function Movie({ view, path, axis, settings, selected, onPick }: {
  view: any; path: number[]; axis: NAxis; settings: ViewerSettings; selected?: number[]
  onPick: (p: Picked, s: NScene) => void
}) {
  const last = axis.heights - 1
  const [h, setH] = React.useState(0)
  const [playing, setPlaying] = React.useState(false)
  const [speed, setSpeed] = React.useState(1)
  const [loop, setLoop] = React.useState(true)
  const reduced = useReducedMotion()
  const rate = reduced ? Math.min(speed, REDUCED_MOTION_MAX_SPEED) : speed
  React.useEffect(() => { setH(0); setPlaying(false) }, [path.join(','), axis.heights])
  React.useEffect(() => {
    if (!playing) return
    const t = setInterval(() => setH(x => {
      if (x < last) return x + 1
      if (loop) return 0
      setPlaying(false)
      return x
    }), 1000 / rate)
    return () => clearInterval(t)
  }, [playing, rate, loop, last])
  const { scene, error } = useNScene(view, [...path, h], 2)
  // keep showing the previous frame while the next one is fetched (marked as such)
  const shown = React.useRef<{ scene: NScene; h: number }>()
  if (scene) shown.current = { scene, h }
  const ev = axis.events.indexOf(h)
  const go = (x: number | undefined) => { if (x !== undefined) { setPlaying(false); setH(Math.max(0, Math.min(last, x))) } }
  return (
    <div data-testid="movie" data-rate={rate} data-reduced-motion={reduced ? 'true' : 'false'} style={{ marginTop: 4 }}>
      <div style={{ display: 'flex', gap: 4, alignItems: 'center', flexWrap: 'wrap' }}>
        <button data-testid="movie-source" onClick={() => go(0)} title="first frame">source</button>
        <button data-testid="movie-prev-event" onClick={() => go(prevEvent(axis.events, h, loop))} title="previous event">⇤</button>
        <button data-testid="movie-step-prev" onClick={() => go(h - 1)} disabled={h === 0} title="previous frame">‹</button>
        <button data-testid="movie-play" onClick={() => setPlaying(!playing)} title={playing ? 'pause' : 'play'}>{playing ? 'pause' : '▶ play'}</button>
        <button data-testid="movie-step-next" onClick={() => go(h + 1)} disabled={h === last} title="next frame">›</button>
        <button data-testid="movie-next-event" onClick={() => go(nextEvent(axis.events, h, loop))} title="next event">⇥</button>
        <button data-testid="movie-target" onClick={() => go(last)} title="last frame">target</button>
        <input type="range" data-testid="movie-scrub" min={0} max={last} value={h}
          onChange={e => go(Number(e.target.value))} style={{ width: 160 }} />
        <select data-testid="movie-speed" value={speed} onChange={e => setSpeed(Number(e.target.value))}
            title={reduced ? `frames per second (reduced motion: at most ${REDUCED_MOTION_MAX_SPEED})` : 'frames per second'}>
          {SPEEDS.map(v => <option key={v} value={v}>{v}×{reduced && v > REDUCED_MOTION_MAX_SPEED ? ` (plays at ${REDUCED_MOTION_MAX_SPEED}×)` : ''}</option>)}
        </select>
        <label><input type="checkbox" data-testid="movie-loop" checked={loop} onChange={e => setLoop(e.target.checked)} /> loop</label>
        {reduced && <span data-testid="movie-reduced" style={{ fontSize: 11, opacity: 0.8 }}>
          reduced motion: at most {REDUCED_MOTION_MAX_SPEED} frame per second; use the step buttons or the slider</span>}
      </div>
      <div style={{ fontSize: 11, margin: '2px 0' }}>
        frame <span data-testid="movie-frame">{heightName(h)}</span> of {axis.heights} along the dim {axis.dim} axis
        {h === 0 && ' (source)'}{h === last && ' (target)'}
        {ev >= 0 && <> · event <span data-testid="movie-event">{axis.eventLabels[ev]}</span>
          {axis.eventsChecked?.[ev] === true && <span data-testid="movie-event-checked" title="the server checked this event as a cell from the frame below to the frame above"> (✓ {heightName(h - 1)} ⇒ {heightName(h + 1)} checked)</span>}
          {axis.eventsChecked?.[ev] === false && <span data-testid="movie-event-unchecked"> (boundary check failed)</span>}</>}
        <span style={{ opacity: 0.7 }}> — the actual slice at this height; no interpolation between frames</span>
        {!scene && shown.current && <span data-testid="movie-loading"> (fetching; showing {heightName(shown.current.h)})</span>}
      </div>
      {error && <div>{error}</div>}
      {shown.current &&
        <SliceBody view={view} scene={shown.current.scene} path={[...path, shown.current.h]} settings={settings}
          selected={selected} onPick={onPick} />}
    </div>)
}

/** The 3D view of the 3-slice at `path` (WebGL2, id-buffer picking), with the linked 2D slice
of the picked occurrence; the SVG frames when WebGL2 is unavailable. */
function View3D({ view, path, sliceDim, settings, picked, setPicked }: {
  view: any; path: number[]; sliceDim: number; settings: ViewerSettings
  picked?: Picked; setPicked: (p: Picked, s: NScene) => void
}) {
  const { scene, error } = useNScene(view, path, 3)
  // why WebGL2 is not used; after a lost context the canvas stays (hidden) to be restored
  const [unavailable, setUnavailable] = React.useState<{ why: string; recoverable: boolean }>()
  const linked = picked && picked.occ.length === path.length + 3 && path.every((h, k) => picked.occ[k] === h)
    ? [...path, picked.occ[path.length]] : undefined
  const linkedScene = useNScene(view, linked ?? path, 2)
  if (sliceDim !== 3) return <div>The 3D view shows a 3-dimensional slice: {sliceDim > 3
    ? `lock ${sliceDim - 3} more outer coordinate(s)` : 'this slice has dimension ' + sliceDim}.</div>
  if (error) return <div>{error}</div>
  if (!scene?.slice) return <div>Loading…</div>
  if (scene.slice.truncated) return <div>This slice is too large to send; lock another coordinate.</div>
  const s = scene
  return <div data-testid="view3d">
    {unavailable &&
      <div data-testid="gl-fallback">
        <div style={{ fontSize: 11 }}>{unavailable.why}: showing the SVG slices instead{unavailable.recoverable ? ' (the 3D view comes back if the context is restored)' : ''}.</div>
        <SliceBody view={view} scene={{ ...s, slice: undefined }} path={path} settings={settings}
          selected={picked?.occ} onPick={setPicked} />
      </div>}
    {(!unavailable || unavailable.recoverable) &&
      <div style={{ display: unavailable ? 'none' : undefined }}>
        <Gl3D scene={s} flip={settings.flip} selected={picked?.occ}
          onUnavailable={(why, recoverable) => setUnavailable({ why, recoverable })}
          onRestored={() => setUnavailable(undefined)}
          onPick={i => {
            const p = s.slice!.points[i]
            const ports = [...new Set(s.slice!.edges.filter(e => (e.src === i || e.tgt === i) && e.port)
              .map(e => `${e.src === i ? 'out' : 'in'} ${e.port}`))]
            setPicked({ occ: p.occ, gen: p.gen, dim: p.dim, ports }, s)
          }} />
      </div>}
    {!unavailable && linked && linkedScene.scene &&
      <div data-testid="linked-slice" style={{ marginTop: 4 }}>
        <div style={{ fontSize: 11 }}>linked 2D slice at {heightName(linked[linked.length - 1])} (the picked occurrence's height):</div>
        <SliceBody view={view} scene={linkedScene.scene} path={linked} settings={settings}
          selected={picked?.occ} onPick={setPicked} />
      </div>}
  </div>
}

/** The textual description of a selected occurrence. */
export function describePicked(s: NScene, p: Picked): string {
  const at = p.occ.map(heightName).join(" ")
  return `${genName(s, p.gen)} (dim ${p.dim}) at ${at}${p.ports.length ? ` · ${p.ports.join(', ')}` : ''}`
}

interface ICandidate { line: string; kind: string; gen?: string; boundary?: string; ok: boolean; error?: string; after?: string }

function ReadOnlyNote({ reason }: { reason: string }) {
  return <div data-testid="read-only" role="status"
      style={{ margin: '2px 0', padding: '2px 6px', borderLeft: '3px solid var(--vscode-editorWarning-foreground, #b58900)' }}>
    Edits are unavailable: {reason}. The moves are still checked and shown.</div>
}

/** Internal-mode moves at the picked occurrence (`diagram? internal`): checked by the server,
inserted as one step of the block by a versioned edit. */
function InternalMoves({ view, picked, closed, uri }: { view: any; picked?: Picked; closed: boolean; uri?: string }) {
  const rs = useRpcSession()
  const ec = React.useContext(EditorContext)
  const [st, setSt] = React.useState<{ key?: string; docVersion?: number; cs?: ICandidate[]; note?: string; error?: string; readOnly?: string }>({})
  const [status, setStatus] = React.useState('')
  // an insertion in flight is cancelled by a new pick or an edit of the document, with feedback
  const { inf, cancel, counts } = useInflight(uri, msg => setStatus(msg))
  const key = picked?.occ.join('.')
  React.useEffect(() => {
    if (!picked || closed) return
    cancel('a new pick')
    let cancelled = false
    rs.call<any, { docVersion: number; candidates: ICandidate[]; note?: string; readOnly?: string }>('Diagram.Widget.rpcInternalSuggest',
      { protocol: PROTOCOL_VERSION, view, occ: picked.occ })
      .then(r => { if (!cancelled) setSt({ key, docVersion: r.docVersion, cs: r.candidates, note: r.note, readOnly: r.readOnly }) })
      .catch(e => { if (!cancelled) setSt({ key, error: errMsg(e) }) })
    return () => { cancelled = true }
  }, [rs, view, key, closed])
  const apply = async (index: number) => {
    if (st.readOnly) return
    const c = st.cs?.[index]
    cancel('another click')
    const t = inf.begin('edit', `the insertion of \`${c?.line ?? ''}\``)
    setStatus('')
    let te: any
    try {
      te = await rs.call<any, any>('Diagram.Widget.rpcInternalEdit',
        { protocol: PROTOCOL_VERSION, docVersion: st.docVersion, view, occ: picked!.occ, index })
    } catch (e) { if (inf.settle(t)) setSt(s => ({ ...s, error: errMsg(e) })); return }
    if (!inf.settle(t)) return
    try { await ec.api.applyEdit({ documentChanges: [te] }) } catch (e) { setSt(s => ({ ...s, error: errMsg(e) })) }
  }
  return (
    <div data-testid="internal-moves" data-cancelled={counts.cancelled} data-discarded={counts.discarded}
        style={{ fontSize: 12, border: '1px solid rgba(128,128,128,0.35)', borderRadius: 4, padding: 4, margin: '4px 0' }}>
      <div style={{ fontSize: 11, opacity: 0.8 }}>internal editor: {closed ? 'the block is finished' :
        picked ? `moves at ${picked.occ.map(heightName).join(' ')}` : 'pick a point of the source or target slice'}</div>
      {st.key === key && st.readOnly && <ReadOnlyNote reason={st.readOnly} />}
      {status && <div data-testid="internal-status" style={{ fontSize: 11 }}>{status}</div>}
      {st.key === key && st.error && <div data-testid="internal-error">{st.error}</div>}
      {st.key === key && st.note && <div data-testid="internal-note">{st.note}</div>}
      {st.key === key && st.cs?.map((c, i) =>
        <div key={i} style={{ margin: '2px 0' }}>
          <button data-testid="imove" data-line={c.line} disabled={!c.ok || !!st.readOnly} onClick={() => { void apply(i) }}
            title={st.readOnly ? `edits are unavailable: ${st.readOnly}` : c.ok ? 'insert this step (checked)' : c.error}><code>{c.line}</code></button>
          {c.after && <span style={{ fontSize: 11, opacity: 0.8 }}> → {c.after}</span>}
          {!c.ok && <span style={{ fontSize: 11 }}> ✗ {c.error}</span>}
        </div>)}
    </div>)
}

export function DiagramViewer(props: ViewerProps) {
  // start where a picture exists: lock the outer axes of a diagram of dimension > 3 at R0
  const [path, setPath] = React.useState<number[]>(() => Array(Math.max(0, props.dim - 3)).fill(0))
  const [settings, setSettings] = React.useState<ViewerSettings>({ flip: false, zoom: 1 })
  const [picked, setPicked] = React.useState<{ p: Picked; scene: NScene }>()
  const { scene, error } = useNScene(props.view, path, 2)
  const free = scene?.axes.find(a => a.locked === undefined)
  const sliceDim = props.dim - path.length
  const z = (f: number) => setSettings({ ...settings, zoom: Math.min(3, Math.max(0.4, +(settings.zoom * f).toFixed(2))) })
  const [mode, setMode] = React.useState<'explore' | 'movie' | '3d'>('explore')
  return (
    <details open className="diagram-viewer" data-testid="diagram-viewer">
      <summary className="mv2 pointer">Diagram viewer: <code>{props.title}</code> ({props.dim}-diagram)</summary>
      <div className="ml1">
        <div style={{ display: 'flex', gap: 6, alignItems: 'center', flexWrap: 'wrap', margin: '4px 0' }}>
          <label title="display transformation: draw the source at the bottom (as homotopy.io); stored heights are unchanged">
            <input type="checkbox" data-testid="flip" checked={settings.flip}
              onChange={e => setSettings({ ...settings, flip: e.target.checked })} /> source at bottom
          </label>
          <button data-testid="zoom-out" onClick={() => z(1 / 1.25)} title="zoom out">−</button>
          <span>{Math.round(settings.zoom * 100)}%</span>
          <button data-testid="zoom-in" onClick={() => z(1.25)} title="zoom in">+</button>
          <span style={{ marginLeft: 8 }}>
            <button data-testid="mode-explore" disabled={mode === 'explore'} onClick={() => setMode('explore')}
              title="all heights of the free axis side by side">slices</button>
            <button data-testid="mode-movie" disabled={mode === 'movie'} onClick={() => setMode('movie')}
              title="play the free axis one height at a time">movie</button>
            <button data-testid="mode-3d" disabled={mode === '3d'} onClick={() => setMode('3d')}
              title="WebGL2 view of a 3-dimensional slice, with id-buffer picking">3D</button>
          </span>
        </div>
        {error && <div data-testid="viewer-error" style={{ opacity: 0.8 }}>{error}</div>}
        {!scene && !error && <div>Loading…</div>}
        {scene && <>
          <div data-testid="breadcrumbs" style={{ fontSize: 11, margin: '2px 0' }}>
            <button data-testid="crumb-root" onClick={() => setPath([])}>{scene.title}</button>
            {scene.axes.filter(a => a.locked !== undefined).map(a =>
              <React.Fragment key={a.depth}> › <button data-testid={`crumb-${a.depth}`}
                onClick={() => setPath(path.slice(0, a.depth + 1))}>dim {a.dim} @ {heightName(a.locked!)}</button></React.Fragment>)}
            <span style={{ opacity: 0.7 }}> ({sliceDim}-dimensional slice{breadcrumbs(scene.axes) ? '' : ': the whole diagram'})</span>
          </div>
          {scene.axes.map(a => <AxisRow key={a.depth} a={a} path={path} setPath={setPath} />)}
          <div className="diagram-pane" style={{ overflow: 'auto', resize: 'both', maxHeight: 560, border: '1px solid rgba(128,128,128,0.35)', borderRadius: 4, padding: 4, marginTop: 4 }}>
            {mode === 'explore' &&
              <SliceBody view={props.view} scene={scene} path={path} settings={settings} selected={picked?.p.occ}
                onPick={(p, sc) => setPicked({ p, scene: sc })} onLock={setPath} />}
            {mode === 'movie' && (free
              ? <Movie view={props.view} path={path} axis={free} settings={settings} selected={picked?.p.occ}
                  onPick={(p, sc) => setPicked({ p, scene: sc })} />
              : <div>The slice is a point: there is nothing to play.</div>)}
            {mode === '3d' && <View3D view={props.view} path={path} sliceDim={sliceDim} settings={settings}
              picked={picked?.p} setPicked={(p, sc) => setPicked({ p, scene: sc })} />}
          </div>
          {picked && <div data-testid="picked" style={{ fontSize: 12, margin: '4px 0' }}>
            Selected: <span className="font-code">{describePicked(picked.scene, picked.p)}</span></div>}
          {props.edit && <InternalMoves view={props.view} picked={picked?.p} closed={!!props.closed} uri={props.pos?.uri} />}
          {scene.slice && <details><summary className="pointer" style={{ fontSize: 11 }}>list view</summary>
            <ul data-testid="list-view" style={{ fontSize: 11 }}>
              {listView(scene).map((l, i) => <li key={i} className="font-code">{l}</li>)}
            </ul></details>}
        </>}
      </div>
    </details>)
}
